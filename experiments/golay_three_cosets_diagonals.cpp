// Exact test of the five-wise diagonal Fourier equations on three Golay cosets.
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
constexpr int sites = 11;
constexpr int words = 177147;
constexpr int characters = 729;
using Word = std::array<int, sites>;
using Eisenstein = std::array<int, 2>;
constexpr std::array<Eisenstein, 3> roots{{{1, 0}, {0, 1}, {-1, -1}}};

Eisenstein subtract(Eisenstein a, Eisenstein b) {
    return {a[0] - b[0], a[1] - b[1]};
}

Eisenstein multiply(Eisenstein a, Eisenstein b) {
    return {a[0] * b[0] - a[1] * b[1],
            a[0] * b[1] + a[1] * b[0] - a[1] * b[1]};
}

bool independent(int a, int b, int c) {
    const auto b0 = subtract(roots[b / 3], roots[a / 3]);
    const auto b1 = subtract(roots[b % 3], roots[a % 3]);
    const auto c0 = subtract(roots[c / 3], roots[a / 3]);
    const auto c1 = subtract(roots[c % 3], roots[a % 3]);
    return multiply(b0, c1) != multiply(b1, c0);
}

std::array<bool, 512> full_rank_masks() {
    std::array<bool, 512> result{};
    for (int a = 0; a < 9; ++a) {
        for (int b = a + 1; b < 9; ++b) {
            for (int c = b + 1; c < 9; ++c) {
                if (independent(a, b, c)) {
                    const int bits = (1 << a) | (1 << b) | (1 << c);
                    for (int mask = 0; mask < 512; ++mask) {
                        result[mask] = result[mask] || (mask & bits) == bits;
                    }
                }
            }
        }
    }
    return result;
}

int encode_character(const Word& w) {
    int result = 0;
    for (int i = 0; i < 6; ++i) {
        const int digit = (2*w[i] + w[i+2] + 2*w[i+3] + w[i+4] + w[i+5]) % 3;
        result = 3 * result + digit;
    }
    return result;
}

void report(const std::map<int, int>& histogram) {
    const char* separator = "";
    for (const auto& [ambiguous, cases] : histogram) {
        std::cout << separator << '\"' << ambiguous << "\":" << cases;
        separator = ",";
    }
}
} // namespace

int main() {
    std::vector<Word> ambient;
    std::vector<Word> reps;
    std::vector<int> syndromes;
    int zero_character_labels = 0;
    for (int i = 0; i < words; ++i) {
        Word word{};
        int number = i;
        int weight = 0;
        for (int& digit : word) {
            digit = number % 3;
            number /= 3;
            weight += digit != 0;
        }
        if (weight <= 5) {
            ambient.push_back(word);
            syndromes.push_back(encode_character(word));
            zero_character_labels += syndromes.back() == 0;
        }
        if (weight > 0 && weight <= 2) {
            reps.push_back(word);
        }
    }
    if (ambient.size() != 21627 || reps.size() != 242 || zero_character_labels != 1) {
        throw std::runtime_error("Unexpected Golay enumeration");
    }
    std::vector<std::vector<std::uint8_t>> phases(reps.size());
    for (std::size_t i = 0; i < reps.size(); ++i) {
        phases[i].reserve(ambient.size());
        for (const auto& w : ambient) {
            int dot = 0;
            for (int k = 0; k < sites; ++k) {
                dot += reps[i][k] * w[k];
            }
            phases[i].push_back(dot % 3);
        }
    }
    const auto full_rank = full_rank_masks();
    std::map<int, int> collinear, noncollinear;
    for (std::size_t i = 0; i < reps.size(); ++i) {
        for (std::size_t j = i + 1; j < reps.size(); ++j) {
            std::array<std::uint16_t, characters> masks{};
            for (std::size_t k = 0; k < ambient.size(); ++k) {
                masks[syndromes[k]] |= 1U << (3 * phases[i][k] + phases[j][k]);
            }
            int ambiguous = 0;
            for (int h = 1; h < characters; ++h) {
                ambiguous += !full_rank[masks[h]];
            }
            bool inverse = true;
            for (int k = 0; k < sites; ++k) {
                inverse = inverse && (reps[i][k] + reps[j][k]) % 3 == 0;
            }
            ++(inverse ? collinear : noncollinear)[ambiguous];
        }
    }
    std::cout << "{\"ambient_labels\":" << ambient.size() << ",\"collinear\":{";
    report(collinear);
    std::cout << "},\"noncollinear\":{";
    report(noncollinear);
    std::cout << "}}\n";
}
