// Enumerate signed Weyl-zero candidates by their nine translation lines.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Word = std::uint32_t;
using Clause = std::vector<int>;
constexpr int points = 27;
constexpr int ray_count = 351;
constexpr Word point_mask = (Word{1} << points) - 1;

int add(int x, int y) {
    int result = 0;
    for (int place = 1; place < points; place *= 3, x /= 3, y /= 3) {
        result += place * ((x % 3 + y % 3) % 3);
    }
    return result;
}

struct Translation {
    std::array<int, points> forward{};
    std::array<std::array<Word, 512>, 3> shifted{};
    std::array<std::array<int, 3>, 9> lines{};

    explicit Translation(int direction) {
        std::array<int, points> inverse{};
        for (int x = 0; x < points; ++x) {
            forward[x] = add(x, direction);
            inverse[forward[x]] = x;
        }
        Word seen = 0;
        int next = 0;
        for (int x = 0; x < points; ++x) {
            if (seen & (Word{1} << x)) continue;
            const int y = forward[x];
            const int z = forward[y];
            lines.at(next++) = {x, y, z};
            seen |= (Word{1} << x) | (Word{1} << y) | (Word{1} << z);
        }
        if (next != 9 || seen != point_mask) throw std::runtime_error("Invalid translation lines");
        for (int chunk = 0; chunk < 3; ++chunk) {
            for (unsigned mask = 1; mask < 512; ++mask) {
                const unsigned bit = std::countr_zero(mask);
                shifted[chunk][mask] = shifted[chunk][mask & (mask - 1)]
                    | (Word{1} << inverse[9 * chunk + bit]);
            }
        }
    }

    Word negatives(Word sign) const {
        return sign ^ (shifted[0][sign & 511] | shifted[1][(sign >> 9) & 511] | shifted[2][sign >> 18]);
    }
};

struct Ray {
    int direction{};
    std::array<Word, 3> masks{};
    std::array<int, 3> counts{};

    bool vanishes(Word sign, const Translation& translation) const {
        const Word negative = translation.negatives(sign);
        const int u = counts[0] - 2 * std::popcount(negative & masks[0]);
        const int v = counts[1] - 2 * std::popcount(negative & masks[1]);
        const int w = counts[2] - 2 * std::popcount(negative & masks[2]);
        return u == v && v == w;
    }
};

struct Contribution {
    int u{};
    int v{};
    Word sign{};
};

class Cursor {
public:
    Cursor(const std::array<Ray, ray_count>& rays, const std::vector<Translation>& translations,
           const std::vector<Clause>& clauses)
        : rays_(rays), translations_(translations), clauses_(clauses) {}

    bool run() {
        for (int ray_index : clauses_.front()) {
            const Ray& ray = rays_[ray_index];
            const Translation& translation = translations_[ray.direction];
            remaining_.clear();
            for (const auto& clause : clauses_) {
                if (std::find(clause.begin(), clause.end(), ray_index) == clause.end()) {
                    remaining_.push_back(&clause);
                }
            }
            set_lines(ray, translation);
            if (visit(0, 0, 0, 0)) return true;
        }
        return false;
    }

    std::uint64_t checks = 0;
    std::uint64_t zero_derivatives = 0;
    Word blocker = 0;

private:
    const std::array<Ray, ray_count>& rays_;
    const std::vector<Translation>& translations_;
    const std::vector<Clause>& clauses_;
    std::vector<const Clause*> remaining_;
    std::array<std::array<Contribution, 4>, 9> choices_{};
    std::array<Word, 256> flips_{};

    void set_lines(const Ray& ray, const Translation& translation) {
        constexpr std::array<int, 3> first = {1, 0, -1};
        constexpr std::array<int, 3> second = {0, 1, -1};
        std::array<int, points> phase{};
        for (int i = 0; i < points; ++i) {
            for (int v = 0; v < 3; ++v) {
                if (ray.masks[v] & (Word{1} << i)) phase[i] = v;
            }
        }
        std::array<Word, 8> line_masks{};
        for (int j = 0; j < 9; ++j) {
            const auto [x, y, z] = translation.lines[j];
            if (j == 0 && x != 0) throw std::runtime_error("Global sign anchor is missing");
            if (j) line_masks[j - 1] = (Word{1} << x) | (Word{1} << y) | (Word{1} << z);
            for (int setting = 0; setting < 4; ++setting) {
                const int sy = setting & 1;
                const int sz = setting >> 1;
                const int px = 1 - 2 * sy;
                const int py = 1 - 2 * (sy ^ sz);
                const int pz = 1 - 2 * sz;
                choices_[j][setting] = {px*first[phase[x]] + py*first[phase[y]] + pz*first[phase[z]],
                                        px*second[phase[x]] + py*second[phase[y]] + pz*second[phase[z]],
                                        (Word{sy != 0} << y) | (Word{sz != 0} << z)};
            }
        }
        for (unsigned i = 1; i < flips_.size(); ++i) {
            flips_[i] = flips_[i & (i - 1)] | line_masks[std::countr_zero(i)];
        }
    }

    bool blocks(Word sign) const {
        for (const Clause* clause : remaining_) {
            bool found = false;
            for (int r : *clause) {
                if (rays_[r].vanishes(sign, translations_[rays_[r].direction])) {
                    found = true;
                    break;
                }
            }
            if (!found) return false;
        }
        return true;
    }

    bool visit(int line, int u, int v, Word relative) {
        if (line == 9) {
            if (u || v) return false;
            ++zero_derivatives;
            for (Word flip : flips_) {
                const Word sign = relative ^ flip;
                ++checks;
                if (blocks(sign)) {
                    blocker = sign;
                    return true;
                }
            }
            return false;
        }
        const int possible = 3 * (9 - line);
        if (u > possible || -u > possible || v > possible || -v > possible) return false;
        for (const auto& choice : choices_[line]) {
            if (visit(line + 1, u + choice.u, v + choice.v, relative | choice.sign)) return true;
        }
        return false;
    }
};
}  // namespace

int main() {
    try {
        std::array<int, 13> directions{};
        for (int& a : directions) {
            if (!(std::cin >> a) || a <= 0 || a >= points) throw std::runtime_error("Invalid direction");
        }
        std::vector<Translation> translations;
        for (int a : directions) translations.emplace_back(a);
        int representative;
        int orbit_size;
        int clause_count;
        while (std::cin >> representative >> orbit_size >> clause_count) {
            if (clause_count <= 0) throw std::runtime_error("No clause provided");
            std::array<Ray, ray_count> rays{};
            for (int r = 0; r < ray_count; ++r) {
                Ray& ray = rays[r];
                ray.direction = r / points;
                auto& p = ray.masks;
                if (!(std::cin >> p[0] >> p[1] >> p[2]) || (p[0] | p[1] | p[2]) != point_mask
                    || (p[0] & p[1]) || (p[0] & p[2]) || (p[1] & p[2])) {
                    throw std::runtime_error("Invalid phase masks");
                }
                for (int i = 0; i < 3; ++i) ray.counts[i] = std::popcount(p[i]);
            }
            std::vector<Clause> clauses(clause_count);
            for (auto& clause : clauses) {
                int size;
                if (!(std::cin >> size) || size <= 0 || size > 13) throw std::runtime_error("Invalid clause size");
                clause.resize(size);
                for (int& r : clause) {
                    if (!(std::cin >> r) || r < 0 || r >= ray_count) throw std::runtime_error("Invalid ray");
                    if ((rays[r].counts[0] - rays[r].counts[2]) % 2
                        || (rays[r].counts[1] - rays[r].counts[2]) % 2) {
                        throw std::runtime_error("A clause contains a ray that cannot vanish");
                    }
                }
            }
            Cursor cursor(rays, translations, clauses);
            const bool blocked = cursor.run();
            std::cout << "{\"representative\":" << representative << ",\"orbit_size\":" << orbit_size
                      << ",\"status\":\"" << (blocked ? "blocking_example" : "excluded")
                      << "\",\"exact_sign_checks\":" << cursor.checks
                      << ",\"zero_derivatives\":" << cursor.zero_derivatives;
            if (blocked) std::cout << ",\"sign_mask\":" << cursor.blocker;
            std::cout << "}" << std::endl;
        }
        if (!std::cin.eof()) throw std::runtime_error("Unexpected input termination");
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
