// Exhaust the last twelfth-root case by enumerating derivatives on nine lines.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int points = 27;
constexpr int directions = 13;
constexpr int graph_count = 729;
constexpr int ray_count = directions * points;
using Mask = std::uint32_t;
using Vector = std::array<int, 4>;
constexpr Mask point_mask = (Mask{1} << points) - 1;
constexpr std::array<std::array<int, 2>, 3> eisenstein{{{1, 0}, {0, 1}, {-1, -1}}};

int add(int x, int y) {
    int result = 0;
    for (int place = 1; place < points; place *= 3, x /= 3, y /= 3) {
        result += place * ((x % 3 + y % 3) % 3);
    }
    return result;
}

struct Translation {
    std::array<int, points> forward{};
    std::array<std::array<Mask, 512>, 3> pullback{};
    std::array<std::array<int, 3>, 9> lines{};

    explicit Translation(int step) {
        std::array<int, points> inverse{};
        for (int x = 0; x < points; ++x) {
            forward[x] = add(x, step);
            inverse[forward[x]] = x;
        }
        Mask seen = 0;
        int count = 0;
        for (int x = 0; x < points; ++x) {
            if (seen & (Mask{1} << x)) continue;
            const int y = forward[x];
            const int z = forward[y];
            lines.at(count++) = {x, y, z};
            seen |= (Mask{1} << x) | (Mask{1} << y) | (Mask{1} << z);
        }
        if (count != 9 || seen != point_mask) throw std::runtime_error("Invalid translation");
        for (int chunk = 0; chunk < 3; ++chunk) {
            for (unsigned bits = 1; bits < 512; ++bits) {
                pullback[chunk][bits] = pullback[chunk][bits & (bits - 1)]
                    | (Mask{1} << inverse[9 * chunk + std::countr_zero(bits)]);
            }
        }
    }

    Mask changes(Mask sign) const {
        return sign ^ (pullback[0][sign & 511] | pullback[1][(sign >> 9) & 511] | pullback[2][sign >> 18]);
    }
};

struct Ray {
    std::array<Mask, 6> bins{};
    std::array<int, 6> sizes{};
    std::array<Vector, points> terms{};
    Mask borrow{};

    Ray() = default;

    Ray(const Translation& translation, Mask low) {
        for (int x = 0; x < points; ++x) {
            int exponent;
            if (!(std::cin >> exponent) || exponent < 0 || exponent >= 3) throw std::runtime_error("Invalid phase");
            const bool left = (low >> x) & 1;
            const bool right = (low >> translation.forward[x]) & 1;
            const int part = left ^ right;
            const bool negative = !left && right;
            const Mask bit = Mask{1} << x;
            const int bin = 3 * part + exponent;
            bins[bin] |= bit;
            ++sizes[bin];
            if (negative) borrow |= bit;
            for (int j = 0; j < 2; ++j) terms[x][2 * part + j] = (negative ? -1 : 1) * eisenstein[exponent][j];
        }
    }

    bool eligible() const {
        for (int i : {0, 3}) {
            if ((sizes[i] ^ sizes[i + 2]) & 1 || (sizes[i + 1] ^ sizes[i + 2]) & 1) return false;
        }
        return true;
    }

    bool zero(Mask changed) const {
        const Mask negative = changed ^ borrow;
        for (int i : {0, 3}) {
            const int a = sizes[i] - 2 * std::popcount(negative & bins[i]);
            const int b = sizes[i + 1] - 2 * std::popcount(negative & bins[i + 1]);
            const int c = sizes[i + 2] - 2 * std::popcount(negative & bins[i + 2]);
            if (a != b || a != c) return false;
        }
        return true;
    }
};

using Clause = std::vector<int>;
struct Choice {
    Vector contribution{};
    Mask sign{};
};

struct Result {
    std::uint64_t derivatives{};
    std::uint64_t visits{};
    std::uint64_t blockers{};
    Mask example{};
};

Result test_ray(int selected, const std::array<Ray, ray_count>& rays,
                const std::vector<Translation>& translations, const std::vector<Clause>& clauses) {
    const auto& translation = translations[selected / points];
    const auto& terms = rays[selected].terms;
    std::array<std::array<Choice, 4>, 9> choices{};
    std::array<Mask, 256> flips{};
    for (int line = 0; line < 9; ++line) {
        const auto [x, y, z] = translation.lines[line];
        if (line > 0) {
            const Mask flip = (Mask{1} << x) | (Mask{1} << y) | (Mask{1} << z);
            for (int m = 0; m < (1 << (line - 1)); ++m) flips[m + (1 << (line - 1))] = flips[m] | flip;
        } else if (x != 0) {
            throw std::runtime_error("The origin is missing from the first line");
        }
        for (int setting = 0; setting < 4; ++setting) {
            const int sy = setting & 1;
            const int sz = setting >> 1;
            Choice& choice = choices[line][setting];
            choice.sign = (Mask{sy != 0} << y) | (Mask{sz != 0} << z);
            for (int i = 0; i < 4; ++i) {
                choice.contribution[i] = (1 - 2 * sy) * terms[x][i]
                    + (1 - 2 * (sy ^ sz)) * terms[y][i] + (1 - 2 * sz) * terms[z][i];
            }
        }
    }

    std::vector<const Clause*> remaining;
    for (const auto& clause : clauses) {
        if (std::find(clause.begin(), clause.end(), selected) == clause.end()) remaining.push_back(&clause);
    }
    std::stable_sort(remaining.begin(), remaining.end(),
                     [](const Clause* a, const Clause* b) { return a->size() < b->size(); });
    auto blocks = [&](Mask sign) {
        return std::all_of(remaining.begin(), remaining.end(), [&](const Clause* clause) {
            return std::any_of(clause->begin(), clause->end(), [&](int ray) {
                return rays[ray].zero(translations[ray / points].changes(sign));
            });
        });
    };

    Result result;
    auto visit = [&](auto&& self, int line, const Vector& current, Mask relative) -> void {
        if (line == 9) {
            if (current != Vector{}) return;
            ++result.derivatives;
            for (Mask flip : flips) {
                const Mask sign = relative ^ flip;
                ++result.visits;
                if (blocks(sign)) {
                    ++result.blockers;
                    result.example = sign;
                }
            }
            return;
        }
        for (const Choice& choice : choices[line]) {
            Vector next{};
            for (int i = 0; i < 4; ++i) next[i] = current[i] + choice.contribution[i];
            self(self, line + 1, next, relative | choice.sign);
        }
    };
    visit(visit, 0, {}, 0);
    return result;
}
}  // namespace

int main() {
    try {
        int representative;
        Mask low;
        if (!(std::cin >> representative >> low) || representative < 0 || low > point_mask || (low & 1))
            throw std::runtime_error("Invalid phase instance");
        std::vector<Translation> translations;
        for (int i = 0; i < directions; ++i) {
            int step;
            if (!(std::cin >> step) || step <= 0 || step >= points) throw std::runtime_error("Invalid step");
            translations.emplace_back(step);
        }
        std::array<Ray, ray_count> rays{};
        for (int r = 0; r < ray_count; ++r) rays[r] = Ray(translations[r / points], low);
        std::vector<Clause> clauses(graph_count);
        for (auto& clause : clauses) {
            for (int direction = 0; direction < directions; ++direction) {
                int ray;
                if (!(std::cin >> ray) || ray < direction * points || ray >= (direction + 1) * points)
                    throw std::runtime_error("Invalid graph ray");
                if (rays[ray].eligible()) clause.push_back(ray);
            }
        }
        const auto selected = std::min_element(clauses.begin(), clauses.end(),
                                               [](const Clause& a, const Clause& b) { return a.size() < b.size(); });
        std::cout << "{\"representative\":" << representative << ",\"low_mask\":" << low
                  << ",\"mandatory_graph\":" << selected - clauses.begin() << ",\"rays\":[";
        bool separator = false;
        for (int ray : *selected) {
            if (separator) std::cout << ',';
            separator = true;
            const auto result = test_ray(ray, rays, translations, clauses);
            std::cout << "{\"ray\":" << ray << ",\"zero_derivatives\":" << result.derivatives
                      << ",\"anchored_sign_visits\":" << result.visits << ",\"blocker_visits\":" << result.blockers;
            if (result.blockers) std::cout << ",\"example\":" << result.example;
            std::cout << '}';
        }
        std::cout << "]}\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
