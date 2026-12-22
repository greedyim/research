#include "../clique_bfs.hpp"
#include <iostream>

using namespace clique_bfs;

namespace {
void require(bool ok) {
    if (!ok) throw std::runtime_error("smoke test failed");
}

template<class Test>
void rejects(Test test) {
    try { test(); }
    catch (const std::invalid_argument&) { return; }
    throw std::runtime_error("invalid input was accepted");
}

void edge(Graph& g, int v, int u) {
    g[u].push_back(v);
    g[v].push_back(u);
}

Graph canonical(Graph sets) {
    for (auto& s : sets) std::sort(s.begin(), s.end());
    std::sort(sets.begin(), sets.end());
    return sets;
}

void expect(const Result& r, const Graph& cuts, const Graph& atoms) {
    require(canonical(r.separators) == cuts);
    require(canonical(r.atoms) == atoms);
}

void paths() {
    // In the p-th power of a path the cuts are consecutive interior
    // p-sets. The atoms are consecutive (p+1)-sets.
    for (int p : {1, 2, 3, 4, 8, 17}) {
        const int n = 100;
        Graph g(n), cuts, atoms;
        for (int i = 0; i < n; ++i) {
            for (int j = i+1; j < n && j <= i+p; ++j) edge(g, i, j);
            if (i+p < n) {
                Vertices bag(p+1);
                std::iota(bag.begin(), bag.end(), i);
                atoms.push_back(bag);
                bag.pop_back();
                if (i) cuts.push_back(bag);
            }
        }
        if (p > 1) {
            auto r = decompose(g, p-1);
            require(r.separators.empty() && r.atoms.size() == 1 && r.atoms[0].size() == n);
        }
        expect(decompose(g, p), cuts, atoms);
        expect(decompose(g, std::numeric_limits<int>::max()), cuts, atoms);
        expect(decompose(g), cuts, atoms);
    }
}
} // namespace

int main() {
    expect(decompose({}), {}, {});
    expect(decompose({{}, {}, {}}, 1), {}, {{0}, {1}, {2}});
    expect(decompose({{1}, {0}, {}}), {}, {{0,1}, {2}});
    const Graph cycle{{1,3}, {0,2}, {1,3}, {2,0}};
    expect(decompose(cycle), {}, {{0,1,2,3}});
    const Graph star{{1,2,3,4}, {0}, {0}, {0}, {0}};
    expect(decompose(star), {{0}}, {{0,1}, {0,2}, {0,3}, {0,4}});
    // The same clique belongs to three different atoms. Include an
    // isolated vertex and an edge component with nonconsecutive IDs.
    Graph g(8);
    edge(g,1,5);
    edge(g,0,6);
    for (int v : {2,4,7}) {
        edge(g,1,v);
        edge(g,5,v);
    }
    expect(decompose(g,1), {}, {{0,6},{1,2,4,5,7},{3}});
    expect(decompose(g), {{1,5}}, {{0,6},{1,2,5},{1,4,5},{1,5,7},{3}});
    Graph complete(20);
    for (int v = 0; v < 20; ++v)
        for (int u = 0; u < v; ++u) edge(complete,u,v);
    auto r = decompose(complete);
    require(r.separators.empty() && r.atoms.size() == 1 && r.atoms[0].size() == 20);
    // A returned clique need not separate. No 3-clique exists in the star.
    require(probe(star,3).empty());
    rejects([&] { (void)decompose(g,0); });
    rejects([&] { (void)decompose(g,-1); });
    rejects([&] { (void)probe(g,2); });
    rejects([&] { (void)probe(cycle,1); });
    rejects([&] { (void)probe(cycle,3); });
    rejects([] { (void)decompose({{0}}); });
    rejects([] { (void)decompose({{-1}}); });
    rejects([] { (void)decompose({{1}}); });
    rejects([] { (void)decompose({{1}, {}}); });
    rejects([] { (void)decompose({{1,1},{0,0}}); });
    paths();
    std::cout << "PASS smoke\n";
}
