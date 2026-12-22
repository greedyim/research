#include "clique_bfs.hpp"
#include <iostream>
#include <string>

namespace {
void print(const clique_bfs::Vertices& set) {
    for (std::size_t i = 0; i < set.size(); ++i)
        std::cout << (i ? " " : "") << set[i];
    std::cout << '\n';
}
} // namespace

int main(int argc, char** argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    bool adaptive = false, pieces = false;
    for (int i = 1; i < argc; ++i) {
        const std::string arg(argv[i]);
        if (arg == "--adaptive") adaptive = true;
        else if (arg == "--pieces") pieces = true;
        else if (arg == "--help") {
            std::cout << "Usage: clique-bfs [--adaptive] [--pieces]\n"
                         "Read n m k (n m with --adaptive), then m zero-based undirected edges.\n"
                         "Print one separator per line. --pieces appends the maximal atoms.\n";
            return 0;
        } else throw std::invalid_argument("unknown option: " + arg);
    }
    int n, k = 0;
    long long m;
    if (!(std::cin >> n >> m) || n < 0 || n == std::numeric_limits<int>::max() ||
        m < 0 || m > 1LL * n * (n - 1) / 2 ||
        (!adaptive && (!(std::cin >> k) || k < 1)))
        throw std::invalid_argument("invalid header, see --help");
    clique_bfs::Graph g(n);
    for (long long i = 0; i < m; ++i) {
        int u, v;
        if (!(std::cin >> u >> v) || u < 0 || u >= n || v < 0 || v >= n)
            throw std::invalid_argument("missing edge or invalid endpoint");
        g[u].push_back(v);
        g[v].push_back(u);
    }
    std::string extra;
    if (std::cin >> extra) throw std::invalid_argument("trailing input");
    auto result = adaptive ? clique_bfs::decompose(g) : clique_bfs::decompose(g, k);
    for (const auto& cut : result.separators) print(cut);
    if (pieces) {
        std::cout << "# pieces\n";
        for (const auto& atom : result.atoms) print(atom);
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << "clique-bfs: " << e.what() << '\n';
    return 1;
}
