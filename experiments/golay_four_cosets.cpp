// Exact diagonal and short-shift screen for four ternary Golay cosets.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <unordered_set>
#include <vector>

namespace {
constexpr int sites = 11;
constexpr int messages = 729;
constexpr int cosets = 243;
constexpr std::uint32_t all_rows = (1U << 27) - 1;
using Word = std::array<int, sites>;
using Support = std::array<int, 4>;
using Mask = std::uint32_t;
using Eisenstein = std::array<int, 2>;
constexpr std::array<int, 6> generator{2, 0, 1, 2, 1, 1};
constexpr std::array<Eisenstein, 3> roots{{{1, 0}, {0, 1}, {-1, -1}}};

Word digits(int code) {
    Word result{};
    for (int& digit : result) {
        digit = code % 3;
        code /= 3;
    }
    return result;
}

int character(const Word& word) {
    int value = 0;
    for (int start = 0; start < 6; ++start) {
        int sum = 0;
        for (int i = 0; i < 6; ++i) sum += word[start + i] * generator[i];
        value = 3 * value + sum % 3;
    }
    return value;
}

int quotient(Word word) {
    for (int start = 5; start >= 0; --start) {
        const int leading = word[start + 5];
        for (int i = 0; i < 6; ++i) {
            word[start + i] = (word[start + i] + (3 - leading) * generator[i]) % 3;
        }
    }
    int code = 0;
    for (int i = 4; i >= 0; --i) code = 3 * code + word[i];
    return code;
}

Eisenstein multiply(Eisenstein a, Eisenstein b) {
    return {a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1]};
}

std::vector<int> selected(Mask mask) {
    std::vector<int> result;
    while (mask) {
        result.push_back(std::countr_zero(mask));
        mask &= mask - 1;
    }
    return result;
}

template<class Predicate>
bool any_subset(Mask mask, int remaining, Mask chosen, const Predicate& predicate) {
    if (remaining == 0) return predicate(chosen);
    while (std::popcount(mask) >= remaining) {
        const Mask next = mask & -mask;
        mask ^= next;
        if (any_subset(mask, remaining - 1, chosen | next, predicate)) return true;
    }
    return false;
}

class Minors {
public:
    Minors() {
        for (Mask columns = 1; columns < 16; ++columns) {
            const auto indices = selected(columns);
            any_subset(all_rows, static_cast<int>(indices.size()), 0, [&](Mask rows) {
                if (nonzero_determinant(selected(rows), indices)) positive_[columns].insert(rows);
                return false;
            });
        }
    }

    int rank(Mask rows, Mask columns) const {
        if (std::popcount(rows) >= 10) return std::popcount(columns);
        for (int order = std::min(std::popcount(rows), std::popcount(columns)); order > 0; --order) {
            const bool found = any_subset(columns, order, 0, [&](Mask subcols) {
                return any_subset(rows, order, 0, [&](Mask subrows) {
                    return positive_[subcols].contains(subrows);
                });
            });
            if (found) return order;
        }
        return 0;
    }

private:
    std::array<std::unordered_set<Mask>, 16> positive_;

    static bool nonzero_determinant(const std::vector<int>& rows, std::vector<int> cols) {
        Eisenstein determinant{0, 0};
        do {
            Eisenstein term{1, 0};
            int sign = 1;
            for (std::size_t i = 0; i < rows.size(); ++i) {
                const std::array<int, 4> exponents{0, rows[i] / 9, rows[i] / 3 % 3, rows[i] % 3};
                term = multiply(term, roots[exponents[cols[i]]]);
                for (std::size_t j = 0; j < i; ++j) if (cols[j] > cols[i]) sign = -sign;
            }
            for (int k = 0; k < 2; ++k) determinant[k] += sign * term[k];
        } while (std::next_permutation(cols.begin(), cols.end()));
        return determinant != Eisenstein{0, 0};
    }
};

struct Labels {
    std::array<Word, cosets> representatives;
    std::array<std::vector<std::uint8_t>, cosets> phases;
    std::vector<int> characters;
};

Labels gather_labels() {
    Labels labels;
    std::array<bool, cosets> found{};
    std::vector<Word> ambient;
    for (int code = 0; code < 177147; ++code) {
        const auto word = digits(code);
        const auto weight = std::count_if(word.begin(), word.end(), [](int a) { return a != 0; });
        if (weight <= 2) {
            const int class_id = quotient(word);
            if (found[class_id]) throw std::runtime_error("Short representatives collide");
            found[class_id] = true;
            labels.representatives[class_id] = word;
        }
        if (weight <= 5) {
            ambient.push_back(word);
            labels.characters.push_back(character(word));
        }
    }
    if (!std::all_of(found.begin(), found.end(), [](bool seen) { return seen; }) || ambient.size() != 21627
        || std::count(labels.characters.begin(), labels.characters.end(), 0) != 1) {
        throw std::runtime_error("Unexpected Golay label distribution");
    }
    for (int id = 0; id < cosets; ++id) {
        auto& values = labels.phases[id];
        values.reserve(ambient.size());
        for (const auto& word : ambient) {
            values.push_back(std::inner_product(word.begin(), word.end(), labels.representatives[id].begin(), 0) % 3);
        }
    }
    return labels;
}

Word permute_word(const Word& word, int shift, int multiplier, int sign) {
    Word result{};
    for (int i = 0; i < sites; ++i) result[(shift + multiplier * i) % sites] = sign * word[i] % 3;
    return result;
}

std::vector<std::array<int, cosets>> symmetries(const std::array<Word, cosets>& representatives) {
    std::vector<std::array<int, cosets>> maps;
    for (int multiplier = 1, step = 0; step < 5; ++step, multiplier = 3 * multiplier % sites) {
        for (int shift = 0; shift < sites; ++shift) {
            for (int sign : {1, 2}) {
                for (int row = 0; row < 6; ++row) {
                    Word word{};
                    std::copy(generator.begin(), generator.end(), word.begin() + row);
                    if (quotient(permute_word(word, shift, multiplier, sign)) != 0) {
                        throw std::runtime_error("Site map fails Golay invariance");
                    }
                }
                auto& map = maps.emplace_back();
                for (int id = 0; id < cosets; ++id) map[id] = quotient(permute_word(representatives[id], shift, multiplier, sign));
            }
        }
    }
    return maps;
}

using DifferenceTable = std::array<std::array<int, cosets>, cosets>;

DifferenceTable quotient_difference() {
    DifferenceTable result{};
    for (int a = 0; a < cosets; ++a) {
        for (int b = 0; b < cosets; ++b) {
            const auto i = digits(a);
            const auto j = digits(b);
            for (int k = 4; k >= 0; --k) result[a][b] = 3 * result[a][b] + (3 + i[k] - j[k]) % 3;
        }
    }
    return result;
}

int support_key(const Support& support) {
    return (support[1] * cosets + support[2]) * cosets + support[3];
}

int mark_orbit(const Support& support, const std::vector<std::array<int, cosets>>& maps,
               const DifferenceTable& difference, std::vector<bool>& seen) {
    int count = 0;
    for (const auto& map : maps) {
        for (int origin : support) {
            Support shifted{};
            for (int i = 0; i < 4; ++i) shifted[i] = difference[map[support[i]]][map[origin]];
            std::sort(shifted.begin(), shifted.end());
            const int key = support_key(shifted);
            if (!seen[key]) {
                seen[key] = true;
                ++count;
            }
        }
    }
    return count;
}

Mask flat_columns(const Labels& labels, const Support& support, const Minors& minors, int& deficient) {
    std::array<Mask, messages> masks{};
    const auto& a = labels.phases[support[1]];
    const auto& b = labels.phases[support[2]];
    const auto& c = labels.phases[support[3]];
    for (std::size_t i = 0; i < labels.characters.size(); ++i) {
        masks[labels.characters[i]] |= 1U << (9 * a[i] + 3 * b[i] + c[i]);
    }
    Mask flat = 15;
    for (int h = 1; h < messages; ++h) {
        const int rank = minors.rank(masks[h], 15);
        if (rank == 4) continue;
        ++deficient;
        for (int j = 0; j < 4; ++j) {
            const Mask bit = 1U << j;
            if (flat & bit && minors.rank(masks[h], 15 ^ bit) == rank) flat ^= bit;
        }
    }
    return flat;
}

bool has_flat_endpoint(const Support& support, Mask flat, const DifferenceTable& difference) {
    std::array<int, cosets> counts{};
    for (int a : support) for (int b : support) if (a != b) ++counts[difference[a][b]];
    for (int i = 0; i < 4; ++i) {
        if (!(flat & (1U << i))) continue;
        for (int j = 0; j < 4; ++j) if (i != j && counts[difference[support[i]][support[j]]] == 1) return true;
    }
    return false;
}

void report(const std::map<int, int>& histogram) {
    const char* comma = "";
    for (const auto& [key, value] : histogram) {
        std::cout << comma << '"' << key << "\":" << value;
        comma = ",";
    }
}
} // namespace

int main() {
    const auto labels = gather_labels();
    const Minors minors;
    const auto maps = symmetries(labels.representatives);
    const auto difference = quotient_difference();
    std::vector<bool> seen(cosets * cosets * cosets);
    std::map<int, int> flat_counts, deficiency_counts;
    std::vector<std::pair<Support, Mask>> remaining;
    int orbits = 0, covered = 0, ruled_out = 0;
    for (int a = 1; a < cosets; ++a) {
        for (int b = a + 1; b < cosets; ++b) {
            for (int c = b + 1; c < cosets; ++c) {
                const Support support{0, a, b, c};
                if (seen[support_key(support)]) continue;
                const int orbit_size = mark_orbit(support, maps, difference, seen);
                ++orbits;
                covered += orbit_size;
                int deficient = 0;
                const Mask flat = flat_columns(labels, support, minors, deficient);
                flat_counts[std::popcount(flat)] += orbit_size;
                deficiency_counts[deficient] += orbit_size;
                if (has_flat_endpoint(support, flat, difference)) ruled_out += orbit_size;
                else remaining.emplace_back(support, flat);
            }
        }
    }
    if (covered != 2332880) throw std::runtime_error("Orbit enumeration did not cover all triples of offsets");
    std::cout << "{\"normalized_supports\":" << covered << ",\"orbit_representatives\":" << orbits
              << ",\"normalized_supports_excluded\":" << ruled_out << ",\"flat_coset_count_histogram\":{";
    report(flat_counts);
    std::cout << "},\"deficient_character_count_histogram\":{";
    report(deficiency_counts);
    std::cout << "},\"remaining_representatives\":[";
    const char* comma = "";
    for (const auto& [support, flat] : remaining) {
        std::cout << comma << '{' << "\"offsets\":[" << support[1] << ',' << support[2] << ',' << support[3]
                  << "],\"flat_mask\":" << flat << '}';
        comma = ",";
    }
    std::cout << "]}\n";
}
