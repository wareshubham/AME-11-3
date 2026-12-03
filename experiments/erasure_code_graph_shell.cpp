// Exhaust the two-edge ternary graph neighborhood of the eleven-qutrit seed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

constexpr int sites = 11;
using Graph = std::array<std::array<int, sites>, sites>;
using Score = std::tuple<int, int, int, int>;

struct Cut {
    std::array<int, 5> inside;
    std::array<int, 6> outside;
};

std::vector<Cut> cuts() {
    std::vector<Cut> result;
    for (unsigned mask = 0; mask < (1u << sites); ++mask) {
        if (__builtin_popcount(mask) != 5) continue;
        Cut cut{};
        int row = 0, col = 0;
        for (int site = 0; site < sites; ++site) {
            if (mask & (1u << site)) cut.inside[row++] = site;
            else cut.outside[col++] = site;
        }
        result.push_back(cut);
    }
    return result;
}

int cut_rank(const Graph& graph, const Cut& cut) {
    int matrix[5][6];
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 6; ++j)
            matrix[i][j] = graph[cut.inside[i]][cut.outside[j]];
    int rank = 0;
    for (int j = 0; j < 6 && rank < 5; ++j) {
        int pivot = rank;
        while (pivot < 5 && matrix[pivot][j] == 0) ++pivot;
        if (pivot == 5) continue;
        for (int k = j; k < 6; ++k) std::swap(matrix[pivot][k], matrix[rank][k]);
        for (int i = rank + 1; i < 5; ++i) {
            const int factor = (matrix[i][j] * matrix[rank][j]) % 3;
            if (factor)
                for (int k = j; k < 6; ++k)
                    matrix[i][k] = (6 + matrix[i][k] - factor * matrix[rank][k]) % 3;
        }
        ++rank;
    }
    return rank;
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("Provide the seed adjacency file");
    std::ifstream input(argv[1]);
    Graph graph{};
    for (auto& row : graph)
        for (int& value : row)
            if (!(input >> value) || value < 0 || value > 2)
                throw std::invalid_argument("Expected a ternary adjacency");
    std::vector<std::pair<int, int>> edges;
    for (int i = 0; i < sites; ++i) {
        if (graph[i][i] != 0) throw std::invalid_argument("Expected a loopless graph");
        for (int j = i + 1; j < sites; ++j) {
            if (graph[i][j] != graph[j][i]) throw std::invalid_argument("Expected a symmetric graph");
            edges.emplace_back(i, j);
        }
    }
    const auto all_cuts = cuts();
    Score best{463, 100000, 463, 100000};
    Graph best_graph{};
    int reference = -1;
    std::array<int, 3> sizes{}, exact{}, best_failures{211, 211, 211};
    auto evaluate = [&](int shell) {
        ++sizes[shell];
        std::array<int, sites> fails{}, losses{};
        int total = 0, total_loss = 0;
        constexpr int power[] = {1, 3, 9, 27, 81, 243};
        for (const Cut& cut : all_cuts) {
            const int loss = power[5 - cut_rank(graph, cut)] - 1;
            if (!loss) continue;
            ++total;
            total_loss += loss;
            for (int site : cut.inside) {
                ++fails[site];
                losses[site] += loss;
            }
        }
        for (int i = 0; i < sites; ++i) {
            if (fails[i] == 0) ++exact[shell];
            best_failures[shell] = std::min(best_failures[shell], fails[i]);
            Score candidate{fails[i], losses[i], total - fails[i], total_loss - losses[i]};
            if (candidate < best) {
                best = candidate;
                best_graph = graph;
                reference = i;
            }
        }
    };
    auto change = [&](int edge, int delta) {
        const auto [i, j] = edges[edge];
        graph[i][j] = (graph[i][j] + delta) % 3;
        graph[j][i] = graph[i][j];
    };
    evaluate(0);
    for (int i = 0; i < int(edges.size()); ++i) {
        for (int a : {1, 2}) {
            change(i, a);
            evaluate(1);
            for (int j = i + 1; j < int(edges.size()); ++j) {
                for (int b : {1, 2}) {
                    change(j, b);
                    evaluate(2);
                    change(j, 3 - b);
                }
            }
            change(i, 3 - a);
        }
    }
    const auto [erasures, erasure_loss, physical, physical_loss] = best;
    std::cout << "{\"shell_sizes\":[" << sizes[0] << ',' << sizes[1] << ',' << sizes[2]
              << "],\"exact_code_reference_counts\":[" << exact[0] << ',' << exact[1] << ',' << exact[2]
              << "],\"best_erasure_failure_by_shell\":[" << best_failures[0] << ',' << best_failures[1]
              << ',' << best_failures[2] << "],\"reference_zero_based\":" << reference
              << ",\"score\":[" << erasures << ',' << erasure_loss << ',' << physical << ',' << physical_loss
              << "],\"adjacency\":[";
    for (int i = 0; i < sites; ++i) {
        if (i) std::cout << ',';
        std::cout << '[';
        for (int j = 0; j < sites; ++j) {
            if (j) std::cout << ',';
            std::cout << best_graph[i][j];
        }
        std::cout << ']';
    }
    std::cout << "]}\n";
}
