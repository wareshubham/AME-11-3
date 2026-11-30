#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int sites = 11;
constexpr int rows = 5;
constexpr int columns = 6;
constexpr int baselines = 243;
constexpr std::array<int, 18> pow3{
    1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441,
    1594323, 4782969, 14348907, 43046721, 129140163
};
using Point = std::array<int, sites>;
using Vector = std::array<int, columns>;
using Matrix = std::array<Point, sites>;
using Monomial = std::vector<int>;
using Polynomial = std::vector<std::pair<int, Monomial>>;

int mod(int value) {
    return (value % 3 + 3) % 3;
}

void require(bool condition, const char* message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

Point digits(int number, int size) {
    Point result{};
    for (int i = 0; i < size; ++i) {
        result[i] = number % 3;
        number /= 3;
    }
    return result;
}

int index(const Vector& v) {
    int result = 0;
    for (int i = 0; i < columns; ++i) {
        result += v[i] * pow3[i];
    }
    return result;
}

struct Basis {
    std::array<Vector, columns> pivots{};
    int rank = 0;

    Vector reduce(Vector value) const {
        for (int i = 0; i < columns; ++i) {
            const int factor = value[i];
            if (factor && pivots[i][i]) {
                for (int j = i; j < columns; ++j) {
                    value[j] = mod(value[j] - factor * pivots[i][j]);
                }
            }
        }
        return value;
    }

    void add(Vector value) {
        value = reduce(value);
        for (int i = 0; i < columns; ++i) {
            if (value[i]) {
                const int inverse = value[i];
                for (int j = i; j < columns; ++j) {
                    value[j] = mod(inverse * value[j]);
                }
                pivots[i] = value;
                ++rank;
                return;
            }
        }
    }
};

struct Cut {
    std::vector<int> a;
    std::vector<int> b;
    Point a_index;
    Point b_index;

    Cut(int n, unsigned mask) {
        a_index.fill(-1);
        b_index.fill(-1);
        for (int i = 0; i < n; ++i) {
            if (mask & (1U << i)) {
                a_index[i] = static_cast<int>(a.size());
                a.push_back(i);
            } else {
                b_index[i] = static_cast<int>(b.size());
                b.push_back(i);
            }
        }
    }
};

std::vector<Cut> cuts(int n, bool cyclic) {
    std::vector<Cut> result;
    const unsigned bound = 1U << n;
    for (unsigned mask = 0; mask < bound; ++mask) {
        if (__builtin_popcount(mask) != n / 2) {
            continue;
        }
        unsigned rotation = mask;
        bool representative = true;
        for (int shift = 1; cyclic && shift < n; ++shift) {
            rotation = ((rotation << 1U) & (bound - 1U)) | (rotation >> (n - 1));
            if (rotation < mask) {
                representative = false;
                break;
            }
        }
        if (representative) {
            result.emplace_back(n, mask);
        }
    }
    return result;
}

std::vector<Point> shifts(int size) {
    std::vector<Point> result;
    for (int code = 1; code < pow3[size]; ++code) {
        int leading = code;
        while (leading % 3 == 0) {
            leading /= 3;
        }
        if (leading % 3 == 1) {
            result.push_back(digits(code, size));
        }
    }
    return result;
}

std::map<Monomial, std::vector<Monomial>> translation_orbits(int degree) {
    std::map<Monomial, std::vector<Monomial>> result;
    for (int code = 0; code < pow3[sites]; ++code) {
        const Point exponent = digits(code, sites);
        Monomial term;
        for (int i = 0; i < sites; ++i) {
            term.insert(term.end(), exponent[i], i);
        }
        if (static_cast<int>(term.size()) != degree) {
            continue;
        }
        std::vector<Monomial> orbit;
        for (int shift = 0; shift < sites; ++shift) {
            Monomial translated;
            for (int i : term) {
                translated.push_back((i + shift) % sites);
            }
            std::sort(translated.begin(), translated.end());
            orbit.push_back(std::move(translated));
        }
        std::sort(orbit.begin(), orbit.end());
        if (term == orbit.front()) {
            require(std::adjacent_find(orbit.begin(), orbit.end()) == orbit.end(),
                    "A nonconstant orbit has a stabilizer");
            result.emplace(term, std::move(orbit));
        }
    }
    return result;
}

struct CubicDifference {
    std::array<Vector, columns> quadratic{};
    std::array<Vector, rows> row_linear{};
    Vector offset{};

    Basis row_space() const {
        Basis basis;
        for (const auto& v : quadratic) {
            basis.add(v);
        }
        for (const auto& v : row_linear) {
            basis.add(v);
        }
        return basis;
    }
};

enum class TermKind { cross_quadratic, two_complement, one_complement };

struct SplitTerm {
    TermKind kind;
    int a0;
    int a1;
    int b0;
    int b1;
    int coefficient;
};

std::vector<SplitTerm> split_terms(const Polynomial& polynomial, const Cut& cut) {
    std::vector<SplitTerm> result;
    for (const auto& [coefficient, term] : polynomial) {
        require(term.size() <= 3, "Gauss test needs degree at most three");
        std::array<int, 3> a{}, b{};
        int na = 0;
        int nb = 0;
        for (int i : term) {
            if (cut.a_index[i] >= 0) {
                a[na++] = cut.a_index[i];
            } else {
                b[nb++] = cut.b_index[i];
            }
        }
        if (na && nb) {
            const auto kind = na == 2 ? TermKind::one_complement :
                              nb == 2 ? TermKind::two_complement : TermKind::cross_quadratic;
            result.push_back({kind, a[0], a[1], b[0], b[1], coefficient});
        }
    }
    return result;
}

CubicDifference cubic_difference(const std::vector<SplitTerm>& terms, const Point& shift) {
    CubicDifference result;
    for (const auto& term : terms) {
        const auto [kind, a0, a1, b0, b1, coefficient] = term;
        const int d0 = shift[a0];
        if (kind == TermKind::two_complement) {
            const int increment = coefficient * d0;
            if (b0 == b1) {
                result.quadratic[b0][b1] += increment;
            } else {
                // The inverse of two is two in F3.
                result.quadratic[b0][b1] += 2 * increment;
                result.quadratic[b1][b0] += 2 * increment;
            }
        } else if (kind == TermKind::one_complement) {
            const int d1 = shift[a1];
            result.offset[b0] += coefficient * d0 * d1;
            result.row_linear[a0][b0] += coefficient * d1;
            result.row_linear[a1][b0] += coefficient * d0;
        } else {
            result.offset[b0] += coefficient * d0;
        }
    }
    for (auto& v : result.quadratic) {
        std::transform(v.begin(), v.end(), v.begin(), mod);
    }
    for (auto& v : result.row_linear) {
        std::transform(v.begin(), v.end(), v.begin(), mod);
    }
    std::transform(result.offset.begin(), result.offset.end(), result.offset.begin(), mod);
    return result;
}

Matrix circulant(int n, int code) {
    const Point coefficient = digits(code, n / 2);
    Matrix graph{};
    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            const int distance = std::min(b - a, n - (b - a));
            graph[a][b] = graph[b][a] = coefficient[distance - 1];
        }
    }
    return graph;
}

Matrix dahbi_graph() {
    const std::array<std::string, sites> source{
        "01021021000", "10102210000", "01012100010", "20102202022",
        "12220220001", "02122022210", "21002200201", "10020200222",
        "00000222011", "00120102100", "00021012100"
    };
    Matrix result{};
    for (int i = 0; i < sites; ++i) {
        for (int j = 0; j < sites; ++j) {
            result[i][j] = source[i][j] - '0';
            require(result[i][j] == source[j][i] - '0', "Dahbi matrix is asymmetric");
        }
    }
    return result;
}

Polynomial graph_phase(const Matrix& graph, int n) {
    Polynomial result;
    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            if (graph[a][b]) {
                result.emplace_back(graph[a][b], Monomial{a, b});
            }
        }
    }
    return result;
}

int evaluate(const Polynomial& p, const Point& word) {
    int value = 0;
    for (const auto& [coefficient, term] : p) {
        int contribution = coefficient;
        for (int i : term) {
            contribution *= word[i];
        }
        value += contribution;
    }
    return mod(value);
}

int derivative_at(const Polynomial& p, const Cut& cut, const Point& row,
                  const Point& shift, const Point& complement) {
    Point before{};
    Point after{};
    for (std::size_t i = 0; i < cut.a.size(); ++i) {
        before[cut.a[i]] = row[i];
        after[cut.a[i]] = mod(row[i] + shift[i]);
    }
    for (std::size_t i = 0; i < cut.b.size(); ++i) {
        before[cut.b[i]] = after[cut.b[i]] = complement[i];
    }
    return mod(evaluate(p, after) - evaluate(p, before));
}

struct Eisenstein {
    int a = 0;
    int b = 0;

    Eisenstein operator+(const Eisenstein& other) const {
        return {a + other.a, b + other.b};
    }

    Eisenstein omega() const {
        return {-b, a - b};
    }

    int norm() const {
        return a * a - a * b + b * b;
    }
};
constexpr std::array<Eisenstein, 3> roots{{{1, 0}, {0, 1}, {-1, -1}}};

using Fourier = std::array<Eisenstein, pow3[columns]>;
Fourier row_fourier(const Polynomial& p, const Cut& cut, const Point& row, const Point& shift) {
    Fourier result{};
    const int size = pow3[cut.b.size()];
    for (int y = 0; y < size; ++y) {
        result[y] = roots[derivative_at(p, cut, row, shift, digits(y, cut.b.size()))];
    }
    for (int stride = 1; stride < size; stride *= 3) {
        for (int block = 0; block < size; block += 3 * stride) {
            for (int j = block; j < block + stride; ++j) {
                const auto a = result[j];
                const auto b = result[j + stride];
                const auto c = result[j + 2 * stride];
                result[j] = a + b + c;
                result[j + stride] = a + b.omega() + c.omega().omega();
                result[j + 2 * stride] = a + b.omega().omega() + c.omega();
            }
        }
    }
    return result;
}

Eisenstein direct_gram(const Polynomial& p, const Cut& cut, const Point& row,
                       const Point& shift, const Vector& linear = {}) {
    Eisenstein result{};
    for (int y = 0; y < pow3[cut.b.size()]; ++y) {
        const auto complement = digits(y, cut.b.size());
        int phase = derivative_at(p, cut, row, shift, complement);
        for (std::size_t j = 0; j < cut.b.size(); ++j) {
            phase += linear[j] * complement[j];
        }
        result = result + roots[mod(phase)];
    }
    return result;
}

int cross_rank(const Matrix& graph, const Cut& cut) {
    Basis basis;
    for (int a : cut.a) {
        Vector column{};
        for (std::size_t i = 0; i < cut.b.size(); ++i) {
            column[i] = graph[a][cut.b[i]];
        }
        basis.add(column);
    }
    return basis.rank;
}

std::array<Vector, rows> cross_generators(const Cut& cut, const Point& shift) {
    std::array<Vector, rows> result{};
    for (std::size_t a = 0; a < cut.a.size(); ++a) {
        for (std::size_t b = 0; b < cut.b.size(); ++b) {
            const int difference = std::abs(cut.a[a] - cut.b[b]);
            const int distance = std::min(difference, sites - difference);
            result[distance - 1][b] += shift[a];
        }
    }
    for (auto& v : result) {
        std::transform(v.begin(), v.end(), v.begin(), mod);
    }
    return result;
}

std::array<Vector, baselines> affine_vectors(const std::array<Vector, rows>& generators, const Vector& offset) {
    std::array<Vector, baselines> result{};
    result[0] = offset;
    for (int k = 0; k < rows; ++k) {
        const int count = pow3[k];
        for (int i = 0; i < count; ++i) {
            for (int j = 0; j < columns; ++j) {
                const int base = result[i][j];
                const int increment = generators[k][j];
                result[i + count][j] = mod(base + increment);
                result[i + 2 * count][j] = mod(base + 2 * increment);
            }
        }
    }
    return result;
}

struct Controls {
    int n10_code = -1;
    int n10_verified_cuts = 0;
    int dahbi_good = 0;
    int dahbi_rank_four = 0;
    int direct_shift_checks = 0;
    int direct_fourier_entries = 0;
};

Controls check_controls() {
    Controls control;
    const auto ten = cuts(10, false);
    for (int code = 0; code < baselines; ++code) {
        const auto graph = circulant(10, code);
        if (std::all_of(ten.begin(), ten.end(), [&](const Cut& cut) { return cross_rank(graph, cut) == 5; })) {
            control.n10_code = code;
            control.n10_verified_cuts = static_cast<int>(ten.size());
            break;
        }
    }
    require(control.n10_code >= 0 && control.n10_verified_cuts == 252, "No ten-site positive control");
    const auto positive = graph_phase(circulant(10, control.n10_code), 10);
    const auto ten_shifts = shifts(5);
    for (const auto& cut : cuts(10, true)) {
        for (const auto& shift : ten_shifts) {
            require(direct_gram(positive, cut, {}, shift).norm() == 0, "Positive control failed in direct arithmetic");
            ++control.direct_shift_checks;
        }
    }
    const auto reference = dahbi_graph();
    const auto phase = graph_phase(reference, sites);
    for (const auto& cut : cuts(sites, false)) {
        const auto rank = cross_rank(reference, cut);
        require(rank == 4 || rank == 5, "Unexpected Dahbi cut rank");
        control.dahbi_good += rank == 5;
        control.dahbi_rank_four += rank == 4;
        if (rank == 4) {
            int nonzero = 0;
            for (const auto& shift : ten_shifts) {
                nonzero += direct_gram(phase, cut, {}, shift).norm() != 0;
                ++control.direct_shift_checks;
            }
            require(nonzero == 1, "Expected exactly one bad unoriented shift for each rank-four cut");
        }
    }
    require(control.dahbi_good == 456 && control.dahbi_rank_four == 6, "Dahbi cut histogram mismatch");

    const auto cut = Cut(5, 3);
    const Polynomial fixture{
        {1, {0, 2, 2}}, {2, {0, 1, 3}}, {1, {0, 4}},
        {2, {1, 2, 4}}, {1, {2, 3, 4}}, {1, {0, 0, 3}}
    };
    const auto fixture_terms = split_terms(fixture, cut);
    for (const auto& shift : shifts(2)) {
        const auto difference = cubic_difference(fixture_terms, shift);
        const auto space = difference.row_space();
        const auto offset = space.reduce(difference.offset);
        long long total = 0;
        for (int s = 0; s < pow3[cut.a.size()]; ++s) {
            const auto row = digits(s, cut.a.size());
            const auto coefficients = row_fourier(fixture, cut, row, shift);
            for (int k = 0; k < pow3[cut.b.size()]; ++k) {
                const auto word = digits(k, cut.b.size());
                Vector linear{};
                std::copy_n(word.begin(), columns, linear.begin());
                const auto direct = direct_gram(fixture, cut, row, shift, linear);
                require(direct.a == coefficients[k].a && direct.b == coefficients[k].b,
                        "Exact Fourier entry failed against direct summation");
                ++control.direct_fourier_entries;
            }
            total += coefficients[0].norm();
        }
        const bool nonzero = offset == Vector{};
        const int expected = nonzero ? pow3[cut.a.size() + 2 * cut.b.size() - space.rank] : 0;
        require(total == expected, "Gauss shift rank failed against direct summation");
    }
    return control;
}

Polynomial orbit_polynomial(const std::vector<Monomial>& orbit, int coefficient) {
    Polynomial result;
    for (const auto& term : orbit) {
        result.emplace_back(coefficient, term);
    }
    return result;
}

struct Score {
    int worst = 0;
    int total = 0;
    int good_orbit_cuts = 0;

    std::pair<int, int> key() const {
        return {worst, total};
    }
};

std::array<Score, baselines> cubic_scores(const Polynomial& p, const std::vector<Cut>& all_cuts,
                                        const std::vector<Point>& all_shifts) {
    std::array<Score, baselines> scores{};
    for (const auto& cut : all_cuts) {
        std::array<int, baselines> defects{};
        const auto terms = split_terms(p, cut);
        for (const auto& shift : all_shifts) {
            const auto difference = cubic_difference(terms, shift);
            const auto basis = difference.row_space();
            const auto offset = basis.reduce(difference.offset);
            const int defect = 2 * pow3[columns - basis.rank];
            if (basis.rank == columns) {
                for (auto& value : defects) {
                    value += defect;
                }
                continue;
            }
            auto generators = cross_generators(cut, shift);
            for (auto& vector : generators) {
                vector = basis.reduce(vector);
            }
            const auto residuals = affine_vectors(generators, offset);
            for (int code = 0; code < baselines; ++code) {
                if (residuals[code] == Vector{}) {
                    defects[code] += defect;
                }
            }
        }
        for (int code = 0; code < baselines; ++code) {
            scores[code].worst = std::max(scores[code].worst, defects[code]);
            scores[code].total += defects[code];
            scores[code].good_orbit_cuts += defects[code] == 0;
        }
    }
    return scores;
}

template<class Iterator>
void write_array(std::ostream& out, Iterator begin, Iterator end) {
    out << "[";
    for (auto i = begin; i != end; ++i) {
        if (i != begin) {
            out << ",";
        }
        out << *i;
    }
    out << "]";
}

void write_example(std::ostream& out, const Score& score, const Monomial& term,
                   int code, int coefficient) {
    const auto quadratic = digits(code, rows);
    out << "{\"monomial\":";
    write_array(out, term.begin(), term.end());
    out << ",\"coefficient\":" << coefficient << ",\"quadratic\":";
    write_array(out, quadratic.begin(), quadratic.begin() + rows);
    out << ",\"worst_defect_numerator\":" << score.worst
        << ",\"orbit_sum_defect_numerator\":" << score.total
        << ",\"ideal_cuts\":" << sites * score.good_orbit_cuts << "}";
}

void write_controls(const Controls& control, const std::string& mode) {
    const auto positive = digits(control.n10_code, 5);
    std::cout << "{\"mode\":\"" << mode << "\",\"control\":\"exact\","
              << "\"ame_10_3_circulant\":";
    write_array(std::cout, positive.begin(), positive.begin() + 5);
    std::cout << ",\"ame_10_3_cuts\":" << control.n10_verified_cuts
              << ",\"dahbi_ideal_cuts\":" << control.dahbi_good
              << ",\"dahbi_rank_four\":" << control.dahbi_rank_four
              << ",\"direct_graph_shift_checks\":" << control.direct_shift_checks
              << ",\"direct_fourier_entries\":" << control.direct_fourier_entries << "}\n";
}

void run_cubic(std::ostream& checkpoint, int start, int count) {
    const auto orbits = translation_orbits(3);
    const auto all_cuts = cuts(sites, true);
    const auto all_shifts = shifts(rows);
    require(orbits.size() == 25 && all_cuts.size() == 42 && all_shifts.size() == 121,
            "Wrong cubic orbit geometry");
    Score best{std::numeric_limits<int>::max(), 0, 0};
    int matches = 0;
    int checked = 0;
    int ties = 0;
    int best_baseline = 0;
    int best_coefficient = 0;
    Monomial best_term;
    int orbit_index = 0;
    for (const auto& [term, orbit] : orbits) {
        const int current = orbit_index++;
        if (current < start || current >= start + count) {
            continue;
        }
        for (int coefficient = 1; coefficient <= 2; ++coefficient) {
            const auto scores = cubic_scores(orbit_polynomial(orbit, coefficient), all_cuts, all_shifts);
            for (int code = 0; code < baselines; ++code) {
                const auto score = scores[code];
                matches += score.worst == 0;
                if (score.key() < best.key()) {
                    best = score;
                    ties = 0;
                    best_term = term;
                    best_coefficient = coefficient;
                    best_baseline = code;
                }
                ties += score.key() == best.key();
                ++checked;
            }
        }
        checkpoint << "{\"mode\":\"cubic\",\"next_orbit\":" << current + 1
                   << ",\"checked\":" << checked << ",\"exact_ame\":" << matches
                   << ",\"tied\":" << ties << ",\"best\":";
        write_example(checkpoint, best, best_term, best_baseline, best_coefficient);
        checkpoint << "}\n" << std::flush;
    }
    require(checked > 0, "Empty cubic search range");
    std::cout << "{\"mode\":\"cubic\",\"checked\":" << checked << ",\"exact_ame\":" << matches
              << ",\"cut_orbits\":" << all_cuts.size() << ",\"projective_shifts\":" << all_shifts.size()
              << ",\"tied\":" << ties << ",\"defect_denominator\":" << pow3[sites]
              << ",\"best\":";
    write_example(std::cout, best, best_term, best_baseline, best_coefficient);
    std::cout << "}\n";
}

struct QuarticScreen {
    int tests = 0;
    std::array<bool, baselines> active{};
    int remaining = baselines;
    int smallest_witness_norm = std::numeric_limits<int>::max();

    QuarticScreen() {
        active.fill(true);
    }
};

void screen_gram(QuarticScreen& screen, const Polynomial& p, const Cut& cut,
                 const Point& row, const Point& shift) {
    const auto transform = row_fourier(p, cut, row, shift);
    const auto cross = affine_vectors(cross_generators(cut, shift), {});
    ++screen.tests;
    for (int code = 0; code < baselines; ++code) {
        if (!screen.active[code]) {
            continue;
        }
        const int norm = transform[index(cross[code])].norm();
        if (norm == 0) {
            continue;
        }
        // Rebuild the whole polynomial and sum directly, including the local
        // row-only phase dropped by the screen. That phase preserves the norm.
        auto full = graph_phase(circulant(sites, code), sites);
        full.insert(full.end(), p.begin(), p.end());
        const int direct_norm = direct_gram(full, cut, row, shift).norm();
        require(direct_norm == norm, "Quartic witness failed against the direct Gram calculation");
        screen.smallest_witness_norm = std::min(screen.smallest_witness_norm, norm);
        screen.active[code] = false;
        --screen.remaining;
    }
}

QuarticScreen quartic_screen(const Polynomial& p, const std::vector<Cut>& all_cuts,
                             const std::vector<Point>& all_shifts, int max_tests) {
    QuarticScreen screen;
    for (int s = 0; s < pow3[rows]; ++s) {
        const auto row = digits(s, rows);
        for (const auto& shift : all_shifts) {
            for (const auto& cut : all_cuts) {
                if (screen.remaining == 0 || screen.tests == max_tests) {
                    return screen;
                }
                screen_gram(screen, p, cut, row, shift);
            }
        }
    }
    return screen;
}

void run_quartic(std::ostream& checkpoint, int start, int count, int max_tests) {
    const auto orbits = translation_orbits(4);
    const auto all_cuts = cuts(sites, true);
    const auto all_shifts = shifts(rows);
    require(orbits.size() == 80 && all_cuts.size() == 42 && all_shifts.size() == 121,
            "Wrong quartic orbit geometry");
    int checked = 0;
    int unresolved = 0;
    int tests = 0;
    int most_tests = 0;
    int orbit_index = 0;
    for (const auto& [term, orbit] : orbits) {
        const int current = orbit_index++;
        if (current < start || current >= start + count) {
            continue;
        }
        for (int coefficient = 1; coefficient <= 2; ++coefficient) {
            const auto screen = quartic_screen(orbit_polynomial(orbit, coefficient), all_cuts,
                                               all_shifts, max_tests);
            checked += baselines;
            unresolved += screen.remaining;
            tests += screen.tests;
            most_tests = std::max(most_tests, screen.tests);
            checkpoint << "{\"mode\":\"quartic\",\"orbit\":" << current
                       << ",\"coefficient\":" << coefficient << ",\"monomial\":";
            write_array(checkpoint, term.begin(), term.end());
            checkpoint << ",\"gram_tests\":" << screen.tests
                       << ",\"direct_rejections\":" << baselines - screen.remaining
                       << ",\"smallest_unnormalized_witness_norm\":";
            if (screen.remaining == baselines) {
                checkpoint << "null";
            } else {
                checkpoint << screen.smallest_witness_norm;
            }
            std::vector<int> surviving_baselines;
            for (int code = 0; code < baselines; ++code) {
                if (screen.active[code]) {
                    surviving_baselines.push_back(code);
                }
            }
            checkpoint << ",\"unresolved_baseline_codes\":";
            write_array(checkpoint, surviving_baselines.begin(), surviving_baselines.end());
            checkpoint << "}\n" << std::flush;
        }
    }
    require(checked > 0, "Empty quartic search range");
    std::cout << "{\"mode\":\"quartic\",\"checked\":" << checked
              << ",\"direct_rejections\":" << checked - unresolved
              << ",\"unresolved\":" << unresolved << ",\"gram_tests\":" << tests
              << ",\"maximum_gram_tests_per_orbit_coefficient\":" << most_tests << "}\n";
}

} // namespace

int main(int argc, char** argv) {
    try {
        if (argc < 3 || argc > 6) {
            throw std::invalid_argument(
                "Usage: cyclic_ternary_phases cubic|quartic CHECKPOINT [START_ORBIT [COUNT [MAX_QUARTIC_TESTS]]]");
        }
        const std::string mode = argv[1];
        const bool cubic = mode == "cubic";
        require(cubic || mode == "quartic", "Unknown phase-search mode");
        require(!cubic || argc <= 5, "Cubic mode exhausts all shifts without a test limit");
        const int orbits = cubic ? 25 : 80;
        const int start = argc >= 4 ? std::stoi(argv[3]) : 0;
        const int count = argc >= 5 ? std::stoi(argv[4]) : orbits - start;
        require(start >= 0 && start < orbits && count > 0 && count <= orbits - start, "Invalid orbit range");
        const int max_tests = argc == 6 ? std::stoi(argv[5]) : 256;
        require(max_tests > 0, "Quartic test limit must be positive");
        std::ofstream checkpoint(argv[2], std::ios::app);
        require(static_cast<bool>(checkpoint), "Unable to open checkpoint");
        write_controls(check_controls(), mode);
        if (cubic) {
            run_cubic(checkpoint, start, count);
        } else {
            run_quartic(checkpoint, start, count, max_tests);
        }
        require(static_cast<bool>(checkpoint), "Unable to write checkpoint");
    } catch (const std::exception& error) {
        std::cerr << error.what() << "\n";
        return 1;
    }
}
