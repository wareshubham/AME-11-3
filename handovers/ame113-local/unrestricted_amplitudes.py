"""Generate the exact unrestricted AME decision problem in SMT-LIB."""
import argparse
import ctypes
import ctypes.util
from itertools import combinations, product
from pathlib import Path


def bv(value, width):
    return f"(_ bv{value} {width})"


def problem(n, d, pinned=None):
    if n < 2 or d < 2:
        raise ValueError("Expected at least two sites and two levels")
    k = n // 2
    bits = (d - 1).bit_length()
    width = n * bits
    index = f"(_ BitVec {width})"
    mask = f"(_ BitVec {n})"
    zero = bv(0, width)
    args = f"((m {mask}) (x {index}) (y {index}))"
    lines = ["(set-logic ALL)", f"(declare-fun a ({index}) Real)",
             f"(declare-fun b ({index}) Real)"]
    if pinned is not None:
        for digits in product(range(d), repeat=n):
            word = bv(sum(v << (bits*j) for j, v in enumerate(digits)), width)
            a, b = pinned.get(digits, (0, 0))
            lines.extend([f"(assert (= (a {word}) {a}))", f"(assert (= (b {word}) {b}))"])
    base = {"r": "(+ (* (a x) (a y)) (* (b x) (b y)))",
            "i": "(- (* (b x) (a y)) (* (a x) (b y)))"}
    for part, expr in base.items():
        lines.append(f"(define-fun {part}0 {args} Real {expr})")
    erased = []
    valid = []
    for j in range(n):
        site_bits = ((1 << bits)-1) << (bits*j)
        clear = bv(((1 << width)-1) ^ site_bits, width)
        kept = f"(= ((_ extract {j} {j}) m) #b1)"
        erased.append(f"(or {kept} (= (bvand (bvor x y) {bv(site_bits,width)}) {zero}))")
        if d != 1 << bits:
            for var in ("x", "y"):
                digit = f"((_ extract {bits*(j+1)-1} {bits*j}) {var})"
                valid.append(f"(bvult {digit} {bv(d,bits)})")
        for part in base:
            prev = f"{part}{j}"
            name = f"{part}{j+1}"
            terms = []
            for v in range(d):
                word = bv(v << (bits*j), width)
                terms.append(f"({prev} m (bvor (bvand x {clear}) {word}) "
                             f"(bvor (bvand y {clear}) {word}))")
            expr = f"(ite {kept} ({prev} m x y) (+ {' '.join(terms)}))"
            # Naming each subtotal prevents exponential macro expansion.
            lines.extend([f"(declare-fun {name} ({mask} {index} {index}) Real)",
                          f"(assert (forall {args} (= ({name} m x y) {expr})))"])
    masks = [bv(sum(1 << j for j in sites), n) for sites in combinations(range(n), k)]
    cuts = "(or " + " ".join(f"(= m {v})" for v in masks) + ")"
    guard = f"(and {' '.join([cuts, *valid, *erased])})"
    target = f"(and (= (* {d**k} (r{n} m x y)) (ite (= x y) 1 0)) (= (i{n} m x y) 0))"
    lines.append(f"(assert (forall {args} (=> {guard} {target})))")
    return "\n".join(lines)


def decide(source, seconds, evidence_path=None, direct_smt=False):
    lib = ctypes.CDLL(ctypes.util.find_library("z3") or "libz3.so.4")
    ptr, string = ctypes.c_void_p, ctypes.c_char_p

    def api(name, result, *args):
        fn = getattr(lib, name)
        fn.restype, fn.argtypes = result, args
        return fn

    config = api("Z3_mk_config", ptr)()
    api("Z3_set_param_value", None, ptr, string, string)(config, b"proof", b"true")
    context = api("Z3_mk_context", ptr, ptr)(config)
    try:
        evaluate = api("Z3_eval_smtlib2_string", string, ptr, string)
        check = "(check-sat-using smt)" if direct_smt else "(check-sat)"
        source = f"(set-option :timeout {seconds*1000})\n{source}\n{check}"
        verdict = evaluate(context, source.encode()).decode().strip()
        if verdict == "unknown":
            print(evaluate(context, b"(get-info :reason-unknown)").decode().strip())
        if verdict in ("sat", "unsat") and evidence_path is not None:
            query = b"(get-model)" if verdict == "sat" else b"(get-proof)"
            evidence_path.write_bytes(evaluate(context, query))
        return verdict
    finally:
        api("Z3_del_context", None, ptr)(context)
        api("Z3_del_config", None, ptr)(config)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=int, default=60)
    parser.add_argument("--direct-smt", action="store_true")
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    print(decide(problem(11, 3), args.seconds, args.evidence, args.direct_smt))
