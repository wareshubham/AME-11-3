"""Combine the two four-copy models on one nine-outcome probability law."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
import gzip
import json
from math import comb, gcd, lcm
from pathlib import Path

from four_copy_balanced_profile import profile_observable_trace
from four_copy_conditioned_moments import conditioned_model
from four_copy_full_gram_sdp import read_weights
from four_copy_gram_cuts import marginal_inequalities, quadratic_terms
from four_copy_harmonic_lift import master_terms
from four_copy_outer_minimum import PHYSICAL_UPPER, frozen_problem
from four_copy_overlap_grams import all_blocks, overlap_inequalities, overlap_rows
from four_copy_pair_exchange import exchanged, representative
from four_copy_pair_moments import sectors
from four_copy_paired_swaps import OUTCOMES, collapse, twice_matrix_coefficients
from four_copy_postselection import Row, covariance_cut
from four_copy_projection_overlap import invariant_rank
from four_copy_shared_profile import (
    BALANCED_LABELS, BALANCED_WORDS, balanced_conditions, balanced_mass, joint_cell_mass,
    profile_mass, shared_profile,
)

CERTIFICATES = Path("certificates")


def add_scaled(destination, source, factor):
    if factor:
        for i, coefficient in source.items():
            destination[i] += factor * coefficient


def clean(row):
    return {i: value for i, value in row.items() if value}


def row_value(row, values):
    return sum(coefficient * values[i] for i, coefficient in row.items() if values[i])


def conversion(counts, detailed):
    raw = sectors()
    encoded = {(irrep, (0, 2, 1, 3)[sign], rank): i
               for i, (irrep, sign, rank, _) in enumerate(raw)}
    permutation = [encoded[outcome[:3]] for outcome in OUTCOMES]
    doubled = twice_matrix_coefficients()
    if any(raw[i][3][j] != 2 * doubled[j][k]
           for j in range(len(doubled)) for k, i in enumerate(permutation)):
        raise ValueError("The two local sector tables disagree")
    cells = list(detailed.cells)
    locate = {cell: i for i, cell in enumerate(cells)}
    corrected = [tuple(n[i] for i in permutation) for n, _ in counts]
    columns = [locate[representative(cell)] for cell in corrected]
    sizes = Counter(columns)
    if len(set(corrected)) != len(counts) or set(sizes) != set(range(len(cells))):
        raise ValueError("Count conversion is not surjective or duplicated")
    if any(sizes[j] != (1 if exchanged(cell) == cell else 2) for j, cell in enumerate(cells)):
        raise ValueError("Wrong copy-exchange orbit sizes")
    return columns, [Q(1, sizes[j]) for j in columns]


class CommonLaw:
    def __init__(self):
        _, self.detail, equalities, inequalities, harmonic_blocks, _ = frozen_problem()
        self.cells = self.detail.cells
        self.n = len(self.cells)
        self.counts, targets, columns, _, _ = conditioned_model()
        self.raw_index, self.raw_factor = conversion(self.counts, self.detail)
        self.overlaps = overlap_rows(self.counts)
        self.gram_blocks = {label: (sizes, block) for label, sizes, block in all_blocks()}
        self.eq, self.ub = [], []
        self.features = defaultdict(dict)
        for j, cell in enumerate(self.cells):
            for feature, coefficient in master_terms(cell):
                self.features[feature][j] = coefficient
            self.features[joint_cell_mass(cell)][j] = 1
        self.profiles = sorted(self.detail.groups)
        self.free = {}
        self.profile_by_free = {}
        self.column_scales = [0.0] * self.n
        for j, cell in enumerate(self.cells):
            shape_row, *_ = self.detail.equalities(cell)
            self.column_scales[j] = float(self.detail.targets[shape_row[0]])
        for profile in self.profiles:
            group = self.detail.groups[profile]
            self.features[profile_mass(profile)] = dict.fromkeys(group, 1)
            scale = max(self.column_scales[j] for j in group)
            for label in BALANCED_LABELS[:2]:
                index = len(self.column_scales)
                feature = balanced_mass(profile, label)
                self.free[feature] = index
                self.profile_by_free[index] = profile
                self.features[feature][index] = 1
                self.column_scales.append(scale / 243**2)

        detail_rows = [defaultdict(int) for _ in self.detail.targets]
        for j, cell in enumerate(self.cells):
            for i, coefficient in self.detail.equalities(cell):
                detail_rows[i][j] += coefficient
        self.eq.extend(("paired_swap", (i,), clean(row), rhs)
                       for i, (row, rhs) in enumerate(zip(detail_rows, self.detail.targets, strict=True)))
        self.eq.extend(self.feature_row(row) for row in equalities)
        self.ub.extend(self.feature_row(row) for row in inequalities)
        for i, cap in enumerate(self.detail.caps):
            if cap < 1:
                self.ub.append(("projection_cap", (i,), dict(self.detail.cap_row(i)), Q(0)))

        conditioned_rows = [defaultdict(int) for _ in targets]
        for i, entries in enumerate(columns(range(len(self.counts)))):
            j = self.raw_index[i]
            factor = 2 * self.raw_factor[i]
            for k, coefficient in entries:
                conditioned_rows[k][j] += int(factor) * coefficient
        self.eq.extend(("conditioned", (i,), clean(row), 2 * rhs)
                       for i, (row, rhs) in enumerate(zip(conditioned_rows, targets, strict=True)))
        del conditioned_rows
        for family, rows in (("conditional_overlap", overlap_inequalities(self.overlaps)),
                             ("conditional_large_marginal", marginal_inequalities(self.overlaps))):
            self.ub.extend((family, (i,), self.raw_row(row, -1), -rhs) for i, (row, rhs) in enumerate(rows))
        conditions = json.loads(gzip.decompress((CERTIFICATES / "four_copy_profile_effects.json.gz").read_bytes()))
        self.eq.extend(("profile_effect_relation", (i,), self.raw_row(dict(row)), Q(0))
                       for i, row in enumerate(conditions["equations"]))
        integrated_caps = {}
        for i, raw_bound in conditions["bounds"]:
            j = self.raw_index[i]
            bound = Q(raw_bound) / self.raw_factor[i]
            integrated_caps[j] = min(bound, integrated_caps.get(j, Q(1)))
        for j, bound in sorted(integrated_caps.items()):
            row = defaultdict(Q)
            row[j] = 1
            add_scaled(row, self.features[profile_mass(collapse(self.cells[j], 0))], -bound)
            self.ub.append(("profile_effect_cap", (j,), clean(row), Q(0)))

        effects = {profile: [self.cells[j] for j in self.detail.groups[profile]] for profile in self.profiles}
        self.balanced, balanced_bounds = balanced_conditions(self.profiles, outer_effects=effects)
        self.ub.extend(self.feature_row(row) for row in balanced_bounds)
        outer = {feature: -value for feature, value in balanced_bounds[0].coefficients.items()}
        self.ub.append(self.feature_row(Row("physical_upper", (), outer, PHYSICAL_UPPER)))
        self.harmonic = dict(harmonic_blocks)
        self.shared = {}
        self.cut_specs = []
        self.add_cuts([("balanced", key, [int(i == j) for j in range(len(block))])
                       for key, block in self.balanced.items() for i in range(len(block))])
        for profile in self.profiles:
            if invariant_rank(profile) != 1:
                continue
            for label, word in zip(BALANCED_LABELS[:2], BALANCED_WORDS[:2], strict=True):
                trace = profile_observable_trace(profile, word)
                row = Row("rank_one_balanced", (profile, label),
                          {balanced_mass(profile, label): Q(1), profile_mass(profile): -trace}, Q(0))
                self.eq.append(self.feature_row(row))

    def raw_row(self, row, factor=1):
        packed = defaultdict(Q)
        for i, coefficient in row.items():
            packed[self.raw_index[i]] += factor * self.raw_factor[i] * coefficient
        return clean(packed)

    def feature_row(self, row):
        coeffs = defaultdict(Q)
        for feature, value in row.coefficients.items():
            add_scaled(coeffs, self.features.get(feature, {}), value)
        return row.family, row.label, clean(coeffs), row.rhs

    def shared_block(self, profile):
        if profile not in self.shared:
            cells = [self.cells[i] for i in self.detail.groups[profile]]
            self.shared[profile] = shared_profile(profile, cells, BALANCED_WORDS[:2], BALANCED_LABELS[:2])
        return self.shared[profile]

    def gram_cut(self, key, direction, centered):
        sizes, block = self.gram_blocks[key]
        plus, minus, degree = key
        expected = len(sizes)
        if len(direction) != expected or (centered and degree != 0):
            raise ValueError(f"Invalid Gram direction for {key}")
        packed = defaultdict(Q)
        for label, coefficient in quadratic_terms(block, direction).items():
            row, denominator = self.overlaps[label]
            add_scaled(packed, self.raw_row(row), -coefficient / denominator)
        center = Q(0)
        if centered:
            outside = 11 - plus - minus
            center = Q(sum(w * comb(outside, n) for w, n in zip(direction, sizes, strict=True))**2,
                       6**plus * 3**minus)
        return "centered_gram" if centered else "overlap_gram", key, clean(packed), -center

    def add_cuts(self, specs):
        seen = {(kind, tuple(key), tuple(vector)) for kind, key, vector in self.cut_specs}
        for kind, key, vector in specs:
            key, vector = tuple(key), tuple(vector)
            if (kind, key, vector) in seen:
                continue
            if not any(vector) or any(type(value) is not int for value in vector):
                raise ValueError("A separating direction must be a nonzero integer vector")
            if kind in ("gram", "centered_gram"):
                row = self.gram_cut(key, vector, centered=kind == "centered_gram")
            else:
                if kind == "shared":
                    block = self.shared_block(key).matrix()
                else:
                    block = {"balanced": self.balanced, "harmonic": self.harmonic}[kind][key]
                if len(vector) != len(block):
                    raise ValueError("Separating direction has wrong size")
                row = self.feature_row(covariance_cut(key, block, vector))
            self.ub.append(row)
            self.cut_specs.append((kind, key, vector))
            seen.add((kind, key, vector))

    def certificate_check(self, y, z, *, repair=False):
        if len(y) != len(self.eq) or len(z) != len(self.ub) or any(w < 0 for w in z):
            raise ValueError("Invalid Farkas multiplier dimensions or signs")
        coefficients = defaultdict(Q)
        rhs = Q(0)
        for weight, (_, _, row, target) in zip(y + z, self.eq + self.ub, strict=True):
            if weight:
                rhs += weight * target
                add_scaled(coefficients, row, weight)
        offsets = defaultdict(Q)
        for i, profile in self.profile_by_free.items():
            if coefficients[i]:
                if not repair:
                    raise ValueError("A free moment column did not cancel")
                offsets[profile] -= abs(coefficients[i])
                coefficients[i] = Q(0)
        minimum = min(coefficients[j] + offsets[collapse(cell, 0)] for j, cell in enumerate(self.cells))
        shift = max(Q(0), -minimum) if repair else Q(0)
        if (not repair and minimum < 0) or rhs + shift >= 0:
            raise ValueError(f"No exact contradiction after repair: target {float(rhs + shift):.6g}")
        if repair:
            lookup = {(label[0], label[1], label[2]): i
                      for i, (family, label, _, _) in enumerate(self.ub) if family == "balanced_profile_cap"}
            by_index = {i: feature for feature, i in self.free.items()}
            for i, (_, profile, label) in by_index.items():
                remainder = sum(weight * row.get(i, 0)
                                for weight, (_, _, row, _) in zip(y + z, self.eq + self.ub, strict=True))
                if remainder:
                    z[lookup[profile, label, -1 if remainder > 0 else 1]] += abs(remainder)
            for i in self.detail.shapes.values():
                y[i] += shift
            return self.certificate_check(y, z)
        return {"negative_target": str(rhs), "minimum_mass_coefficient": str(minimum),
                "checked_mass_columns": self.n, "checked_free_columns": len(self.free)}

    def seed_diagnostics(self):
        diagnostics = {}
        for name in ("four_copy_full_gram_sdp", "four_copy_profile_gram_sdp"):
            raw = read_weights(CERTIFICATES / f"{name}.json.gz")
            packed = [Q(0)] * len(self.column_scales)
            for i, weight in raw.items():
                packed[self.raw_index[i]] += weight
            if any(raw.get(i, 0) != packed[j] * self.raw_factor[i] for i, j in enumerate(self.raw_index)):
                raise ValueError("The archive is not constant on each exchange orbit")
            equalities, bounds = Counter(), Counter()
            for family, _, row, target in self.eq:
                if all(j < self.n for j in row) and row_value(row, packed) != target:
                    equalities[family] += 1
            for family, _, row, target in self.ub:
                if all(j < self.n for j in row) and row_value(row, packed) > target:
                    bounds[family] += 1
            upper = next(row for family, _, row, _ in self.ub if family == "physical_upper")
            diagnostics[name] = {"mass": str(sum(packed)), "outer_fourth_approx": float(row_value(upper, packed)),
                                 "violated_mass_equalities": dict(equalities), "violated_mass_bounds": dict(bounds)}
        return diagnostics


def primitive(values):
    scale = lcm(*(value.denominator for value in values))
    integers = [int(value * scale) for value in values]
    common = gcd(*integers)
    return [value // common for value in integers]


def separate(problem, values, shared_limit):
    def violated_direction(matrix):
        import numpy as np
        dense = np.array(matrix, dtype=float)
        eigenvalues, vectors = np.linalg.eigh((dense + dense.T) / 2)
        scale = max(np.max(abs(dense)), 1e-30)
        if eigenvalues[0] >= -1e-8 * scale:
            return None
        return primitive([Q(float(x)).limit_denominator(4096) for x in vectors[:, 0]])

    cuts = []
    overlap_values = {key: row_value(problem.raw_row(row), values) / float(denominator)
                      for key, (row, denominator) in problem.overlaps.items()}
    for key, (sizes, block) in problem.gram_blocks.items():
        plus, minus, degree = key
        actual = [[sum(coef * overlap_values[label] for label, coef in entry.items())
                   for entry in row] for row in block]
        for kind in ("gram", "centered_gram") if degree == 0 else ("gram",):
            if kind == "centered_gram":
                outside = 11 - plus - minus
                actual = [[value - comb(outside, sizes[i]) * comb(outside, sizes[j]) / (6**plus * 3**minus)
                           for j, value in enumerate(row)] for i, row in enumerate(actual)]
            if direction := violated_direction(actual):
                cuts.append((kind, key, direction))
    groups = sorted(problem.profiles, key=lambda group: (
        group != (4, 1, 2, 4), -sum(values[i] for i in problem.detail.groups[group]), group))
    sources = [("harmonic", problem.harmonic), ("balanced", problem.balanced),
               ("shared", {key: problem.shared_block(key).matrix() for key in groups[:shared_limit]})]
    for kind, blocks in sources:
        for key, block in blocks.items():
            actual = []
            for row in block:
                entries = [problem.feature_row(entry) for entry in row]
                actual.append([row_value(entry[2], values) - float(entry[3]) for entry in entries])
            if direction := violated_direction(actual):
                cuts.append((kind, key, direction))
    return cuts


def numerical(problem, seconds, method):
    from array import array
    import highspy as hi
    import numpy as np
    from scipy.sparse import csr_matrix

    ids, values, offsets = array("i"), array("d"), array("i", [0])
    rows = problem.eq + problem.ub
    row_scales, targets = [], []
    for _, _, row, rhs in rows:
        dense = [(j, float(value) * problem.column_scales[j]) for j, value in row.items()]
        scale = max(abs(float(rhs)), max((abs(v) for _, v in dense), default=0.0)) or 1
        row_scales.append(scale)
        targets.append(float(rhs) / scale)
        ids.extend(j for j, _ in dense)
        values.extend(value / scale for _, value in dense)
        offsets.append(len(ids))
    n, m = len(problem.column_scales), len(problem.eq)
    matrix = csr_matrix((values, ids, offsets), shape=(len(rows), n)).tocsc()
    lp = hi.HighsLp()
    lp.num_col_, lp.num_row_ = n, len(rows)
    lp.col_cost_, lp.col_upper_ = np.zeros(n), np.full(n, hi.kHighsInf)
    lp.col_lower_ = np.r_[np.zeros(problem.n), np.full(n - problem.n, -hi.kHighsInf)]
    lp.row_upper_ = np.array(targets)
    lp.row_lower_ = np.r_[targets[:m], np.full(len(rows) - m, -hi.kHighsInf)]
    lp.a_matrix_.format_ = hi.MatrixFormat.kColwise
    lp.a_matrix_.start_, lp.a_matrix_.index_, lp.a_matrix_.value_ = matrix.indptr, matrix.indices, matrix.data
    solver = hi.Highs()
    for name, value in {"threads": 1, "random_seed": 0, "time_limit": float(seconds), "solver": method,
                        "small_matrix_value": 1e-12, "primal_feasibility_tolerance": 1e-9,
                        "dual_feasibility_tolerance": 1e-9}.items():
        if solver.setOptionValue(name, value) != hi.HighsStatus.kOk:
            raise ValueError(f"HiGHS rejected {name}")
    # Tiny scaled entries may be dropped by HiGHS with kWarning. The
    # certificate replay always retains them in the original rational rows.
    if solver.passModel(lp) == hi.HighsStatus.kError:
        raise ValueError("HiGHS rejected the model")
    solver.run()
    status = solver.getModelStatus()
    if status == hi.HighsModelStatus.kInfeasible:
        _, present, ray = solver.getDualRay()
        if present:
            multipliers = [-float(value) / scale for value, scale in zip(ray, row_scales, strict=True)]
            for denominator in (10**12, 10**17, 10**22):
                y = [Q(value).limit_denominator(denominator) for value in multipliers[:m]]
                z = [Q(max(0, value)).limit_denominator(denominator) for value in multipliers[m:]]
                try:
                    check = problem.certificate_check(y, z, repair=True)
                    return str(status), None, {"equalities": list(map(str, y)), "inequalities": list(map(str, z)),
                                               "check": check}
                except ValueError as error:
                    print(f"Farkas reconstruction {denominator}: {error}", flush=True)
    if status == hi.HighsModelStatus.kOptimal:
        physical = np.asarray(solver.getSolution().col_value) * problem.column_scales
        return str(status), physical, None
    return str(status), None, None


def run(output, seconds, rounds, shared_limit, method):
    problem = CommonLaw()
    report = {"raw_columns": len(problem.counts), "orbit_columns": problem.n, "free_moments": len(problem.free),
              "equalities": len(problem.eq), "seed_diagnostics": problem.seed_diagnostics(), "rounds": []}
    print(json.dumps({key: value for key, value in report.items() if key != "rounds"}), flush=True)
    for iteration in range(1, rounds + 1):
        record = {"cuts": problem.cut_specs.copy(), "inequalities": len(problem.ub)}
        report["rounds"].append(record)
        output.write_text(json.dumps(report, indent=2) + "\n")
        status, values, dual = numerical(problem, seconds, method)
        record["solver_status"] = status
        if dual:
            record["farkas"] = dual
        if values is not None:
            record["outer_fourth_approx"] = float(row_value(
                next(row for family, _, row, _ in problem.ub if family == "physical_upper"), values))
            old = len(problem.cut_specs)
            problem.add_cuts(separate(problem, values, shared_limit))
            record["added_cuts"] = len(problem.cut_specs) - old
            record["added_by_kind"] = dict(Counter(kind for kind, _, _ in problem.cut_specs[old:]))
        output.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({"round": iteration, **{k: v for k, v in record.items() if k not in ("cuts", "farkas")}}),
              flush=True)
        if values is None or not record["added_cuts"]:
            break


def verify(path):
    report = json.loads(path.read_text())
    problem = CommonLaw()
    final = report["rounds"][-1]
    problem.add_cuts(final["cuts"])
    certificate = final["farkas"]
    check = problem.certificate_check(list(map(Q, certificate["equalities"])),
                                      list(map(Q, certificate["inequalities"])))
    if check != certificate["check"]:
        raise ValueError("Farkas replay differs")
    print(json.dumps(check, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=int, default=300)
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--shared-profiles", type=int, default=8)
    parser.add_argument("--method", choices=("simplex", "ipm"), default="simplex")
    args = parser.parse_args()
    if args.verify:
        verify(args.verify)
    else:
        run(args.output, args.seconds, args.rounds, args.shared_profiles, args.method)
