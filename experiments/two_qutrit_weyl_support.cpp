#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>

using Label = std::array<int, 4>;
using Plane = std::array<int, 4>;
using State = std::array<int, 9>;

Label canonical_ray(Label label) {
    for (const int coordinate : label) {
        if (coordinate == 0) continue;
        if (coordinate == 2) {
            for (int &entry : label) entry = 2 * entry % 3;
        }
        return label;
    }
    throw std::logic_error("The zero vector has no ray");
}

bool commute(const Label &left, const Label &right) {
    const int rz_dot_lx = right[2] * left[0] + right[3] * left[1];
    const int lz_dot_rx = left[2] * right[0] + left[3] * right[1];
    return (rz_dot_lx - lz_dot_rx) % 3 == 0;
}

struct Expectation {
    std::array<int, 9> target;
    std::array<int, 9> phase;

    // State entries are -1 for zero and 0..5 for powers of zeta = 1 + omega.
    bool nonzero(const State &state) const {
        constexpr std::array<int, 6> constant{1, 1, 0, -1, -1, 0};
        constexpr std::array<int, 6> omega{0, 1, 1, 0, -1, -1};
        int a = 0;
        int b = 0;
        for (int y = 0; y < 9; ++y) {
            if (state[y] < 0 || state[target[y]] < 0) continue;
            const int power = (6 + state[y] - state[target[y]] + phase[y]) % 6;
            a += constant[power];
            b += omega[power];
        }
        return a != 0 || b != 0;
    }
};

int main() {
    std::set<Label> ray_set;
    for (int i = 1; i < 81; ++i) {
        ray_set.insert(canonical_ray({i % 3, i / 3 % 3, i / 9 % 3, i / 27}));
    }
    if (ray_set.size() != 40) throw std::logic_error("Wrong ray count");
    std::array<Label, 40> rays;
    std::copy(ray_set.begin(), ray_set.end(), rays.begin());

    std::set<Plane> planes;
    for (int u = 0; u < 40; ++u) {
        for (int v = u + 1; v < 40; ++v) {
            if (!commute(rays[u], rays[v])) continue;
            Plane plane{};
            int next = 0;
            for (int coefficient_u = 0; coefficient_u < 3; ++coefficient_u) {
                for (int coefficient_v = 0; coefficient_v < 3; ++coefficient_v) {
                    Label label{};
                    for (int j = 0; j < 4; ++j) {
                        label[j] = (coefficient_u * rays[u][j] + coefficient_v * rays[v][j]) % 3;
                    }
                    if (label == Label{} || canonical_ray(label) != label) continue;
                    const auto ray = std::lower_bound(rays.begin(), rays.end(), label);
                    if (ray == rays.end() || *ray != label || next >= 4) {
                        throw std::logic_error("Invalid plane");
                    }
                    plane[next++] = ray - rays.begin();
                }
            }
            if (next != 4) throw std::logic_error("Wrong plane size");
            std::sort(plane.begin(), plane.end());
            planes.insert(plane);
        }
    }
    if (planes.size() != 40) throw std::logic_error("Wrong plane count");

    std::array<Expectation, 40> expectations;
    for (int ray = 0; ray < 40; ++ray) {
        for (int y = 0; y < 9; ++y) {
            const auto [x0, x1, z0, z1] = rays[ray];
            expectations[ray].target[y] = (y % 3 + x0) % 3 + 3 * ((y / 3 + x1) % 3);
            expectations[ray].phase[y] = 2 * ((z0 * (y % 3) + z1 * (y / 3)) % 3);
        }
    }

    std::uint64_t states = 0;
    for (int first = 0, tails = 5764801; first < 9; ++first, tails /= 7) {
        State state;
        state.fill(-1);
        state[first] = 0;  // Normalize the common phase by the first nonzero entry.
        for (int tail = 0; tail < tails; ++tail) {
            for (int i = first + 1, code = tail; i < 9; ++i, code /= 7) {
                state[i] = code % 7 - 1;
            }
            ++states;
            std::array<int, 40> nonzero;
            nonzero.fill(-1);
            bool complete_plane = false;
            for (const Plane &plane : planes) {
                complete_plane = true;
                for (const int ray : plane) {
                    if (nonzero[ray] == -1) nonzero[ray] = expectations[ray].nonzero(state);
                    if (nonzero[ray] == 0) {
                        complete_plane = false;
                        break;
                    }
                }
                if (complete_plane) break;
            }
            if (!complete_plane) {
                std::cout << "{\"states_checked\":" << states << ",\"counterexample\":[";
                for (int i = 0; i < 9; ++i) std::cout << (i == 0 ? "" : ",") << state[i];
                std::cout << "]}\n";
                return 0;
            }
        }
    }
    std::cout << "{\"states_checked\":" << states << ",\"counterexample\":null}\n";
}
