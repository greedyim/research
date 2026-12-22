// Input generator: cases.py. Expected outputs come from independent.py.
#include "../clique_bfs.hpp"
#include <iostream>
#include <string>

using namespace clique_bfs;

namespace {
int read_int() {
    int x;
    if (!(std::cin >> x)) throw std::runtime_error("incomplete test case");
    return x;
}
Vertices read_list() {
    Vertices xs(read_int());
    for (int& x : xs) x = read_int();
    return xs;
}

// Map the current numbering back to the representative. Keep duplicates
// across sets so that an implementation printing a separator twice fails.
Vertices normalize(const Graph& sets, const Vertices& original) {
    Vertices values;
    for (const auto& s : sets) {
        int mask = 0;
        for (int v : s) {
            int bit = 1 << original.at(v);
            if (mask & bit) throw std::runtime_error("repeated vertex");
            mask |= bit;
        }
        values.push_back(mask);
    }
    std::sort(values.begin(), values.end());
    return values;
}
void check(const Result& got, const Vertices& original, const Vertices& cuts,
           const Vertices& atoms) {
    if (normalize(got.separators, original) != cuts)
        throw std::runtime_error("incorrect separators");
    if (normalize(got.atoms, original) != atoms)
        throw std::runtime_error("incorrect atoms");
    for (const auto& cut : got.separators)
        if (!std::is_sorted(cut.begin(), cut.end()))
            throw std::runtime_error("unsorted separator");
}
} // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int graphs = 0, bounded = 0, adaptive = 0, trials = 0;
    int id = 0, start = 0, k = 0;
    try {
        const int count = read_int();
        for (; graphs < count; ++graphs) {
            id = read_int();
            int n = read_int(), connected = read_int(), starts = read_int();
            if (n < 3 || n > 20) throw std::runtime_error("test size out of range");
            Graph cuts(n), atoms(n);
            for (k = 1; k <= n - 2; ++k) {
                cuts[k] = read_list();
                atoms[k] = read_list();
            }
            for (start = 0; start < starts; ++start) {
                auto original = read_list();
                Graph g(n);
                for (auto& row : g) row = read_list();
                for (k = 1; k <= n - 2; ++k) {
                    check(decompose(g, k), original, cuts[k], atoms[k]);
                    ++bounded;
                }
                k = 0;
                check(decompose(g), original, cuts[n-2], atoms[n-2]);
                ++adaptive;
                if (!connected) continue;
                for (k = 2; k <= n - 2; ++k) {
                    auto s = probe(g, k);
                    ++trials;
                    if (s.empty()) {
                        if (cuts[k-1] != cuts[n-2])
                            throw std::runtime_error("missed large separator");
                    } else {
                        if (static_cast<int>(s.size()) != k)
                            throw std::runtime_error("wrong clique size");
                        for (int i = 0; i < k; ++i) {
                            const auto& row = g.at(s[i]);
                            for (int j = 0; j < i; ++j)
                                if (std::find(row.begin(), row.end(), s[j]) == row.end())
                                    throw std::runtime_error("invalid clique witness");
                        }
                    }
                }
            }
        }
        if (count < 1 || read_int() != -1) throw std::runtime_error("missing end marker");
    } catch (const std::exception& e) {
        std::cerr << "id=" << id << " start=" << start << " k/h=" << k
                  << " (0 = adaptive): " << e.what() << '\n';
        return 1;
    }
    std::cout << "PASS graphs=" << graphs << " bounded=" << bounded
              << " adaptive=" << adaptive << " probes=" << trials << '\n';
}
