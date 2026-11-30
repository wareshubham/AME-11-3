// Independent exhaustive sweep of all anchored high-bit masks.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Mask = std::uint32_t;
constexpr int points = 27;
constexpr int ray_count = 13 * points;
constexpr int graph_count = 729;

struct Coordinate {
    Mask plus{};
    Mask minus{};
    int baseline{};
};

struct Ray {
    std::array<Coordinate, 4> coefficients{};
    bool possible = true;

    bool zero(Mask differences) const {
        for (const Coordinate& coordinate : coefficients) {
            const int change = std::popcount(coordinate.plus & differences)
                - std::popcount(coordinate.minus & differences);
            if (coordinate.baseline != 2 * change) return false;
        }
        return true;
    }
};

struct Direction {
    std::array<std::array<Mask, 128>, 4> lut{};

    void read() {
        std::array<int, points> source{};
        for (int& x : source) {
            if (!(std::cin >> x) || x < 0 || x >= points) throw std::runtime_error("Invalid shift");
        }
        for (int chunk = 0; chunk < 4; ++chunk) {
            for (int pattern = 1; pattern < 128; ++pattern) {
                Mask moved = 0;
                for (int x = 0; x < points; ++x) {
                    if (source[x] / 7 == chunk && ((pattern >> (source[x] % 7)) & 1)) moved |= Mask{1} << x;
                }
                lut[chunk][pattern] = moved;
            }
        }
    }

    Mask derivative(Mask signs) const {
        return signs ^ lut[0][signs & 127] ^ lut[1][(signs >> 7) & 127]
            ^ lut[2][(signs >> 14) & 127] ^ lut[3][signs >> 21];
    }
};
}  // namespace

int main() {
    try {
        std::array<Direction, 13> directions{};
        for (Direction& direction : directions) direction.read();
        std::array<Ray, ray_count> rays{};
        for (Ray& ray : rays) {
            for (Coordinate& coordinate : ray.coefficients) {
                if (!(std::cin >> coordinate.plus >> coordinate.minus)
                    || (coordinate.plus & coordinate.minus) || ((coordinate.plus | coordinate.minus) >> points))
                    throw std::runtime_error("Invalid coefficient support");
                coordinate.baseline = std::popcount(coordinate.plus) - std::popcount(coordinate.minus);
                if (coordinate.baseline % 2) ray.possible = false;
            }
        }
        std::array<std::vector<int>, graph_count> graphs{};
        for (auto& graph : graphs) {
            for (int direction = 0; direction < 13; ++direction) {
                int r;
                if (!(std::cin >> r) || r < direction * points || r >= (direction + 1) * points)
                    throw std::runtime_error("Invalid graph");
                if (rays[r].possible) graph.push_back(r);
            }
        }
        int mandatory;
        if (!(std::cin >> mandatory) || mandatory < 0 || mandatory >= graph_count)
            throw std::runtime_error("Invalid mandatory graph");
        const auto& key = graphs[mandatory];
        std::vector<unsigned> ray_hits(key.size());
        std::array<unsigned, graph_count> rejection_counts{};
        unsigned kept = 0;
        unsigned blockers = 0;
        for (Mask code = 0; code < (Mask{1} << 26); ++code) {
            const Mask signs = code << 1;
            auto zero = [&](int r) { return rays[r].zero(directions[r / points].derivative(signs)); };
            bool candidate = false;
            for (std::size_t j = 0; j < key.size(); ++j) {
                if (zero(key[j])) {
                    ++ray_hits[j];
                    candidate = true;
                }
            }
            if (!candidate) continue;
            ++kept;
            int g = 0;
            for (const auto& graph : graphs) {
                bool blocked = false;
                for (int r : graph) {
                    if (zero(r)) {
                        blocked = true;
                        break;
                    }
                }
                if (!blocked) {
                    ++rejection_counts[g];
                    break;
                }
                ++g;
            }
            if (g == graph_count) ++blockers;
        }
        std::cout << "{\"assignments\":" << (Mask{1} << 26) << ",\"mandatory_signs\":" << kept
                  << ",\"blockers\":" << blockers << ",\"ray_hits\":[";
        for (std::size_t j = 0; j < ray_hits.size(); ++j) {
            if (j) std::cout << ',';
            std::cout << ray_hits[j];
        }
        std::cout << "],\"rejecting_graphs\":[";
        bool comma = false;
        for (int j = 0; j < graph_count; ++j) {
            if (!rejection_counts[j]) continue;
            if (comma) std::cout << ',';
            std::cout << '[' << j << ',' << rejection_counts[j] << ']';
            comma = true;
        }
        std::cout << "]}\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
