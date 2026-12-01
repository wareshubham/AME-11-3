// Enumerate and reduce contraction identities for the independent rank replay.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using Key = std::uint64_t;
using Word = std::array<int, 11>;
using Permutation = std::array<int, 4>;
using Histogram = std::array<int, 24>;

struct Group {
    std::vector<Permutation> permutations;
    std::array<int, 256> index{};
    std::array<int, 24> inverses{};
    std::array<int, 24> signs{};
    int anchor_action[24][24][24]{};

    static int code(const Permutation& permutation, int copies) {
        int value = 0;
        for (int i = 0; i < copies; ++i) {
            value = 4 * value + permutation[i];
        }
        return value;
    }

    void init(int copies) {
        Permutation current{0, 1, 2, 3};
        do {
            index[code(current, copies)] = static_cast<int>(permutations.size());
            permutations.push_back(current);
        } while (std::next_permutation(current.begin(), current.begin() + copies));
        for (int p = 0; p < size(); ++p) {
            Permutation inverse{};
            int sign = 1;
            for (int i = 0; i < copies; ++i) {
                inverse[permutations[p][i]] = i;
                for (int j = 0; j < i; ++j) {
                    if (permutations[p][j] > permutations[p][i]) {
                        sign = -sign;
                    }
                }
            }
            inverses[p] = index[code(inverse, copies)];
            signs[p] = sign;
        }
        for (int a = 0; a < size(); ++a) {
            const auto& inverse = permutations[inverses[a]];
            for (int c = 0; c < size(); ++c) {
                const auto& conjugator = permutations[c];
                for (int p = 0; p < size(); ++p) {
                    Permutation transformed{};
                    for (int i = 0; i < copies; ++i) {
                        transformed[conjugator[i]] = conjugator[inverse[permutations[p][i]]];
                    }
                    anchor_action[a][c][p] = index[code(transformed, copies)];
                }
            }
        }
    }

    int size() const { return static_cast<int>(permutations.size()); }
};

Key pack(const Histogram& histogram) {
    Key result = 0;
    for (int i = 0; i < 24; ++i) {
        for (int copies = 0; copies < histogram[i]; ++copies) {
            result = (result << 5) | static_cast<Key>(i);
        }
    }
    return result;
}

// A lexicographically minimal word puts a most frequent label at identity.
// The transforms enumerate the ways of doing this and are also used to mark
// every normalized representative of an orbit that has already been processed.
template<class Callback>
void normalized_images(const Histogram& histogram, const Group& group, Callback accept) {
    int highest = *std::max_element(histogram.begin(), histogram.end());
    for (int a = 0; a < group.size(); ++a) {
        if (histogram[a] != highest) {
            continue;
        }
        for (int c = 0; c < group.size(); ++c) {
            Histogram image{};
            for (int p = 0; p < group.size(); ++p) {
                image[group.anchor_action[a][c][p]] = histogram[p];
            }
            accept(pack(image));
        }
    }
}

class Replay {
public:
    Replay(int sites, int dimension, int support)
        : n(sites), k(dimension + 1), limit(support) {
        for (int copies = 1; copies <= k; ++copies) {
            groups[copies].init(copies);
        }
        powers[0] = 1;
        for (int i = 1; i <= n / 2 * k; ++i) {
            powers[i] = powers[i - 1] * dimension;
        }
    }

    void enumerate() {
        for (int support = 1; support <= limit; ++support) {
            for (int zeros = 1; zeros < n; ++zeros) {
                background[0] = zeros;
                extend(1, n - 1 - zeros, zeros, support - 1);
            }
            if (!pending.empty()) {
                throw std::logic_error("Some normalized orbit images were not visited");
            }
        }
        std::cerr << "normalized=" << generated << " distinct=" << distinct << '\n';
    }

    void read_words(bool reduce_only) {
        std::string line;
        while (std::getline(std::cin, line)) {
            std::istringstream input(line);
            Word word{};
            const int length = reduce_only ? n : n - 1;
            for (int i = 0; i < length; ++i) {
                if (!(input >> word[i]) || word[i] < 0 || word[i] >= groups[k].size()) {
                    throw std::invalid_argument("Invalid background permutation");
                }
            }
            if (input >> line) {
                throw std::invalid_argument("Extra data after the background");
            }
            if (reduce_only) {
                const auto [key, exponent] = reduce(word);
                std::cout << key << ' ' << exponent << '\n';
            } else {
                emit(word);
            }
        }
    }

private:
    int n, k, limit;
    std::array<Group, 5> groups;
    std::array<std::int64_t, 21> powers{};
    Histogram background{};
    std::unordered_set<Key> pending;
    std::size_t generated = 0;
    std::size_t distinct = 0;

    // Follow every surviving wire in the original network. Each deleted
    // bra is connected to its deleted ket at all sites.
    std::pair<Key, int> reduce(const Word& word) const {
        std::array<int, 4> joined{-1, -1, -1, -1};
        Permutation active{0, 1, 2, 3};
        int copies = k;
        int exponent = 0;
        int edges[11][4]{};
        while (copies) {
            int best_count = 0, best_ket = 0, best_bra = 0;
            for (int i = 0; i < copies; ++i) {
                int counts[4]{};
                int ket = active[i];
                for (int site = 0; site < n; ++site) {
                    const auto& permutation = groups[k].permutations[word[site]];
                    int bra = permutation[ket];
                    while (joined[bra] >= 0) {
                        bra = permutation[joined[bra]];
                    }
                    edges[site][i] = bra;
                    ++counts[bra];
                }
                for (int bra = 0; bra < k; ++bra) {
                    if (counts[bra] > best_count) {
                        best_count = counts[bra];
                        best_ket = i;
                        best_bra = bra;
                    }
                }
            }
            if (2 * best_count < n) {
                break;
            }
            exponent += n - best_count;
            joined[best_bra] = active[best_ket];
            std::move(active.begin() + best_ket + 1, active.begin() + copies,
                      active.begin() + best_ket);
            --copies;
        }
        if (!copies) {
            return {0, exponent};
        }
        int bra_index[4]{};
        int rank = 0;
        for (int b = 0; b < k; ++b) {
            if (joined[b] < 0) {
                bra_index[b] = rank++;
            }
        }
        const Group& group = groups[copies];
        Histogram forward{}, backward{};
        for (int site = 0; site < n; ++site) {
            Permutation permutation{};
            for (int i = 0; i < copies; ++i) {
                permutation[i] = bra_index[edges[site][i]];
            }
            int label = group.index[Group::code(permutation, copies)];
            ++forward[label];
            ++backward[group.inverses[label]];
        }
        Key signature = UINT64_MAX;
        auto minimize = [&signature](Key key) { signature = std::min(signature, key); };
        normalized_images(forward, group, minimize);
        normalized_images(backward, group, minimize);
        return {(static_cast<Key>(copies) << 56) | signature, exponent};
    }

    void emit(Word word) const {
        std::map<Key, std::int64_t> row;
        for (int p = 0; p < groups[k].size(); ++p) {
            word[n - 1] = p;
            auto [key, exponent] = reduce(word);
            row[key] += groups[k].signs[p] * powers[n / 2 * k - exponent];
        }
        for (const auto& [key, value] : row) {
            if (value) {
                std::cout << key << ' ' << value << ' ';
            }
        }
        std::cout << '\n';
    }

    void extend(int next, int remaining, int ceiling, int labels_left) {
        if (remaining < labels_left || remaining > ceiling * labels_left
            || groups[k].size() - next < labels_left) {
            return;
        }
        if (!labels_left) {
            ++generated;
            Key key = pack(background);
            if (pending.erase(key)) {
                return;
            }
            ++distinct;
            normalized_images(background, groups[k], [this, key](Key image) {
                if (image != key) {
                    pending.insert(image);
                }
            });
            Word word{};
            int offset = 0;
            for (int label = 0; label < groups[k].size(); ++label) {
                std::fill_n(word.begin() + offset, background[label], label);
                offset += background[label];
            }
            emit(word);
            return;
        }
        for (int label = next; label < groups[k].size(); ++label) {
            for (int count = 1; count <= std::min(ceiling, remaining); ++count) {
                background[label] = count;
                extend(label + 1, remaining - count, ceiling, labels_left - 1);
            }
            background[label] = 0;
        }
    }
};

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    try {
        if (argc != 4) {
            throw std::invalid_argument("Usage: contraction-rows SITES DIMENSION SUPPORT|terms|reduce");
        }
        int n = std::stoi(argv[1]);
        int d = std::stoi(argv[2]);
        const std::string mode = argv[3];
        const bool stdin_words = mode == "terms" || mode == "reduce";
        int support = stdin_words ? n - 1 : std::stoi(mode);
        if (n < 2 || n > 11 || d < 2 || d > 3 || support < 1 || support >= n) {
            throw std::invalid_argument("Unsupported dimensions");
        }
        Replay replay(n, d, support);
        if (stdin_words) {
            replay.read_words(mode == "reduce");
        } else {
            replay.enumerate();
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
