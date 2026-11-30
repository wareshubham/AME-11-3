// Exhaust ternary phase functions on three qutrits up to quadratics and affine maps.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Point = std::array<int, 3>;
using Table = std::array<int, 27>;
using Symmetric = std::array<int, 6>;
using Packed = std::uint64_t;

constexpr int variables = 17;
constexpr int chunk_width = 5;
constexpr int chunks = 4;
constexpr int chunk_states = 1024;
constexpr std::uint32_t classes = 129140163;
constexpr Packed bit_mask = (Packed{1} << variables) - 1;
constexpr std::array<int, chunks> place = {1, 243, 59049, 14348907};

int mod3(int value) {
    const int remainder = value % 3;
    return remainder < 0 ? remainder + 3 : remainder;
}

int encode(const Point& p) {
    return p[0] + 3 * p[1] + 9 * p[2];
}

Point point(int index) {
    return {index % 3, index / 3 % 3, index / 9};
}

int dot(const Point& p, const Point& q) {
    return mod3(p[0] * q[0] + p[1] * q[1] + p[2] * q[2]);
}

Point add(const Point& p, const Point& q) {
    return {(p[0] + q[0]) % 3, (p[1] + q[1]) % 3, (p[2] + q[2]) % 3};
}

Packed digit(int position, int value) {
    return value ? Packed{1} << (position + (value - 1) * variables) : 0;
}

Packed sum(Packed a, Packed b) {
    const Packed a1 = a & bit_mask;
    const Packed a2 = a >> variables;
    const Packed b1 = b & bit_mask;
    const Packed b2 = b >> variables;
    const Packed a0 = bit_mask ^ (a1 | a2);
    const Packed b0 = bit_mask ^ (b1 | b2);
    const Packed c1 = (a0 & b1) | (a1 & b0) | (a2 & b2);
    const Packed c2 = (a0 & b2) | (a2 & b0) | (a1 & b1);
    return c1 | (c2 << variables);
}

std::array<int, chunks> chunk_keys(Packed state) {
    std::array<int, chunks> result{};
    for (int i = 0; i < chunks; ++i) {
        const int shift = chunk_width * i;
        const Packed lo = ((state & bit_mask) >> shift) & 31;
        const Packed hi = ((state >> variables) >> shift) & 31;
        result[i] = static_cast<int>(lo | (hi << 5));
    }
    return result;
}

const std::array<int, 10> anchors = {0, 1, 2, 3, 6, 9, 18, 4, 10, 12};
const std::array<int, variables> free_points = [] {
    std::array<int, variables> result{};
    int next = 0;
    for (int i = 0; i < 27; ++i) {
        if (std::find(anchors.begin(), anchors.end(), i) == anchors.end()) {
            result.at(next++) = i;
        }
    }
    if (next != variables) throw std::runtime_error("Wrong quadratic gauge size");
    return result;
}();

Table normalize(const Table& values) {
    const int constant = values[0];
    Point linear{};
    Point square{};
    const std::array<int, 3> axis = {1, 3, 9};
    for (int i = 0; i < 3; ++i) {
        linear[i] = mod3(values[2 * axis[i]] - values[axis[i]]);
        square[i] = mod3(values[axis[i]] - constant - linear[i]);
    }
    const int xy = mod3(values[4] - constant - linear[0] - linear[1] - square[0] - square[1]);
    const int xz = mod3(values[10] - constant - linear[0] - linear[2] - square[0] - square[2]);
    const int yz = mod3(values[12] - constant - linear[1] - linear[2] - square[1] - square[2]);
    Table result{};
    for (int i = 0; i < 27; ++i) {
        const auto p = point(i);
        const int quadratic = constant + dot(linear, p)
            + square[0] * p[0] * p[0] + square[1] * p[1] * p[1] + square[2] * p[2] * p[2]
            + xy * p[0] * p[1] + xz * p[0] * p[2] + yz * p[1] * p[2];
        result[i] = mod3(values[i] - quadratic);
    }
    for (int anchor : anchors) {
        if (result[anchor]) throw std::runtime_error("Quadratic interpolation failed");
    }
    return result;
}

Point transform(int generator, const Point& p) {
    switch (generator) {
        case 0: return {p[1], p[2], p[0]};
        case 1: return {(p[0] + p[1]) % 3, p[1], p[2]};
        case 2: return {mod3(-p[0]), p[1], p[2]};
        case 3: return {(p[0] + 1) % 3, p[1], p[2]};
        default: throw std::runtime_error("Unknown affine generator");
    }
}

struct AffineAction {
    std::array<int, chunk_states> ranks{};
    std::array<std::array<std::array<Packed, chunk_states>, chunks>, 4> image{};

    AffineAction() {
        for (int key = 0; key < chunk_states; ++key) {
            const int lo = key & 31;
            const int hi = key >> 5;
            if (lo & hi) continue;
            int power = 1;
            for (int j = 0; j < chunk_width; ++j, power *= 3) {
                ranks[key] += power * (((lo >> j) & 1) + 2 * ((hi >> j) & 1));
            }
        }
        for (int generator = 0; generator < 4; ++generator) {
            std::array<Packed, variables> basis{};
            for (int j = 0; j < variables; ++j) {
                Table pullback{};
                for (int x = 0; x < 27; ++x) {
                    pullback[x] = encode(transform(generator, point(x))) == free_points[j];
                }
                const Table representative = normalize(pullback);
                for (int i = 0; i < variables; ++i) {
                    basis[j] |= digit(i, representative[free_points[i]]);
                }
            }
            for (int chunk = 0; chunk < chunks; ++chunk) {
                for (int key = 0; key < chunk_states; ++key) {
                    const int lo = key & 31;
                    const int hi = key >> 5;
                    if (lo & hi) continue;
                    Packed value = 0;
                    for (int j = 0; j < chunk_width && chunk * chunk_width + j < variables; ++j) {
                        const Packed term = basis[chunk * chunk_width + j];
                        if ((lo >> j) & 1) value = sum(value, term);
                        if ((hi >> j) & 1) value = sum(value, ((term & bit_mask) << variables) | (term >> variables));
                    }
                    image[generator][chunk][key] = value;
                }
            }
        }
    }

    std::uint32_t rank(Packed state) const {
        const auto keys = chunk_keys(state);
        int value = 0;
        for (int j = 0; j < chunks; ++j) value += place[j] * ranks[keys[j]];
        return static_cast<std::uint32_t>(value);
    }

    Packed apply(int generator, const std::array<int, chunks>& keys) const {
        const auto& table = image[generator];
        return sum(sum(table[0][keys[0]], table[1][keys[1]]),
                   sum(table[2][keys[2]], table[3][keys[3]]));
    }
};

Packed unrank(std::uint32_t value) {
    Packed result = 0;
    for (int i = 0; i < variables; ++i, value /= 3) result |= digit(i, value % 3);
    return result;
}

Table phase_table(Packed state) {
    Table result{};
    for (int i = 0; i < variables; ++i) {
        result[free_points[i]] = ((state >> i) & 1) + 2 * ((state >> (i + variables)) & 1);
    }
    return result;
}

Point frequency(const Symmetric& a, const Point& v) {
    return {mod3(a[0] * v[0] + a[1] * v[1] + a[2] * v[2]),
            mod3(a[1] * v[0] + a[3] * v[1] + a[4] * v[2]),
            mod3(a[2] * v[0] + a[4] * v[1] + a[5] * v[2])};
}

struct WeylControl {
    std::vector<Point> directions;
    std::array<std::array<int, 27>, 13> shifted{};
    std::array<std::array<int, 27>, 27> characters{};
    std::array<std::array<int, 13>, 729> graph{};

    WeylControl() {
        for (int i = 1; i < 27; ++i) {
            const auto v = point(i);
            for (int digit : v) {
                if (!digit) continue;
                if (digit == 1) directions.push_back(v);
                break;
            }
        }
        if (directions.size() != 13) throw std::runtime_error("Wrong projective direction count");
        for (int x = 0; x < 27; ++x) {
            for (int r = 0; r < 13; ++r) shifted[r][x] = encode(add(point(x), directions[r]));
            for (int b = 0; b < 27; ++b) characters[b][x] = dot(point(b), point(x));
        }
        for (int code = 0; code < 729; ++code) {
            const auto a = matrix(code);
            for (int r = 0; r < 13; ++r) graph[code][r] = encode(frequency(a, directions[r]));
        }
    }

    static Symmetric matrix(int code) {
        Symmetric a{};
        for (int& value : a) {
            value = code % 3;
            code /= 3;
        }
        return a;
    }

    std::pair<int, int> complete_graph(const Table& f) const {
        std::array<std::array<int, 27>, 13> squared{};
        for (int r = 0; r < 13; ++r) {
            Table derivative{};
            for (int x = 0; x < 27; ++x) derivative[x] = mod3(f[x] - f[shifted[r][x]]);
            for (int b = 0; b < 27; ++b) {
                Point counts{};
                for (int x = 0; x < 27; ++x) ++counts[(derivative[x] + characters[b][x]) % 3];
                const int u = counts[0] - counts[2];
                const int v = counts[1] - counts[2];
                squared[r][b] = u * u - u * v + v * v;
            }
        }
        for (int code = 0; code < 729; ++code) {
            int minimum = 729;
            for (int r = 0; r < 13 && minimum; ++r) minimum = std::min(minimum, squared[r][graph[code][r]]);
            if (minimum) return {code, minimum};
        }
        return {-1, 0};
    }
};

}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::runtime_error("Pass one output JSON-lines path");
        std::ofstream output(argv[1]);
        if (!output) throw std::runtime_error("Cannot open output");
        const AffineAction action;
        const WeylControl weyl;
        std::vector<std::uint64_t> visited((classes + 63) / 64, 0);
        auto insert = [&](std::uint32_t index) {
            const std::uint64_t bit = Packed{1} << (index % 64);
            auto& word = visited.at(index / 64);
            if (word & bit) return false;
            word |= bit;
            return true;
        };
        std::vector<Packed> orbit;
        orbit.reserve(303264);
        int orbits = 0;
        int blocked = 0;
        int worst_numerator = 729;
        std::uint32_t covered = 0;
        for (std::uint32_t index = 0; index < classes; ++index) {
            if (!insert(index)) continue;
            const Packed initial = unrank(index);
            if (action.rank(initial) != index) throw std::runtime_error("Rank and unrank disagree");
            orbit.clear();
            orbit.push_back(initial);
            for (std::size_t head = 0; head < orbit.size(); ++head) {
                const auto keys = chunk_keys(orbit[head]);
                for (int generator = 0; generator < 4; ++generator) {
                    const Packed next = action.apply(generator, keys);
                    if (insert(action.rank(next))) orbit.push_back(next);
                }
            }
            const auto [matrix_code, numerator] = weyl.complete_graph(phase_table(initial));
            ++orbits;
            covered += static_cast<std::uint32_t>(orbit.size());
            output << "{\"representative\":" << index << ",\"orbit_size\":" << orbit.size()
                   << ",\"matrix_code\":" << matrix_code << ",\"min_squared_numerator\":" << numerator << "}" << std::endl;
            if (matrix_code < 0) {
                ++blocked;
                std::cout << "Blocking orbit at " << index << std::endl;
            } else {
                worst_numerator = std::min(worst_numerator, numerator);
            }
            if (orbits % 100 == 0) std::cout << orbits << " orbits, " << covered << " classes" << std::endl;
        }
        if (covered != classes) throw std::runtime_error("Orbit coverage is incomplete");
        const std::string report = "{\"status\":\"complete\",\"classes\":" + std::to_string(covered)
            + ",\"orbits\":" + std::to_string(orbits) + ",\"blocking_orbits\":" + std::to_string(blocked)
            + ",\"worst_numerator_in_found_graphs\":" + std::to_string(worst_numerator) + "}";
        output << report << std::endl;
        std::cout << report << std::endl;
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
