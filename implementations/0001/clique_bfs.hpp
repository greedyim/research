#ifndef RESEARCH_CLIQUE_BFS_HPP
#define RESEARCH_CLIQUE_BFS_HPP

// Clique minimal separators and maximal atoms (papers 0001-A and 0001-B).
// Header-only C++17. Public entry points are at the end of this file.
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

namespace clique_bfs {

using Vertices = std::vector<int>;
using Graph = std::vector<Vertices>;

struct Result {
    std::vector<Vertices> separators;
    std::vector<Vertices> atoms;
};

namespace detail {
using Index = std::size_t;
using Indices = std::vector<Index>;

inline int order(const Graph& g) { return static_cast<int>(g.size()); }

inline void validate(const Graph& g) {
    if (g.size() >= static_cast<Index>(std::numeric_limits<int>::max()))
        throw std::length_error("too many vertices");
    const int n = order(g);
    Graph incoming(n);
    Vertices seen(n, -1);
    for (int u = 0; u < n; ++u) {
        for (int v : g[u]) {
            if (v < 0 || v >= n || u == v || seen[v] == u)
                throw std::invalid_argument("invalid neighbor, loop or duplicate edge");
            seen[v] = u;
            incoming[v].push_back(u);
        }
    }
    std::fill(seen.begin(), seen.end(), -1);
    for (int u = 0; u < n; ++u) {
        for (int v : g[u]) seen[v] = u;
        for (int v : incoming[u])
            if (seen[v] != u) throw std::invalid_argument("asymmetric adjacency lists");
    }
}

// Each blocked vertex is treated as already visited.
inline Graph components(const Graph& g, std::vector<char> seen = {}) {
    seen.resize(g.size(), false);
    Graph groups;
    for (int u = 0; u < order(g); ++u) {
        if (seen[u]) continue;
        seen[u] = true;
        groups.push_back({u});
        auto& queue = groups.back();
        for (Index i = 0; i < queue.size(); ++i) {
            for (int v : g[queue[i]]) {
                if (!seen[v]) {
                    seen[v] = true;
                    queue.push_back(v);
                }
            }
        }
    }
    return groups;
}

// Linear-time core peeling. A clique has at most degeneracy + 1 vertices.
inline int degeneracy(const Graph& g) {
    const int n = order(g);
    Vertices degree(n), position(n), first(n), by_degree(n);
    for (int v = 0; v < n; ++v) {
        degree[v] = static_cast<int>(g[v].size());
        ++first[degree[v]];
    }
    std::partial_sum(first.begin(), first.end(), first.begin());
    for (int v = 0; v < n; ++v) {
        position[v] = --first[degree[v]];
        by_degree[position[v]] = v;
    }
    int d = 0;
    for (int i = 0; i < n; ++i) {
        int u = by_degree[i];
        d = std::max(d, degree[u]);
        for (int v : g[u]) {
            if (degree[v] <= degree[u]) continue;
            int j = first[degree[v]]++;
            int w = by_degree[j];
            std::swap(by_degree[position[v]], by_degree[j]);
            std::swap(position[v], position[w]);
            --degree[v];
        }
    }
    return d;
}

template<class T, class Key>
inline void stable_count(std::vector<T>& items, Index keys, Key key) {
    Indices offsets(keys + 1);
    for (const auto& x : items) ++offsets[key(x) + 1];
    std::partial_sum(offsets.begin(), offsets.end(), offsets.begin());
    std::vector<T> out(items.size());
    for (auto& x : items) {
        const Index dest = offsets[key(x)]++;
        out[dest] = std::move(x);
    }
    items.swap(out);
}

struct Region {
    int least, size;
    Indices parts; // Earlier nodes in the disjoint-union DAG.
};

struct Label {
    Vertices ids;
    bool forbidden = false;
};

struct Block {
    int real; // -1 after contraction, even for a contracted singleton
    Index node;
    Label tag;
};

struct Task {
    Graph q; // Quotient. Parallel edges may survive a contraction.
    std::vector<Block> blocks;
    Index region;
    int depth;
};

struct Candidate {
    Index node;
    int context_size;
    Vertices boundary;
};

enum class Mode { bounded, threshold };

class Search {
    const Graph& g;
    const int limit; // k for bounded search, h for a threshold trial
    const bool trial;
    const Index stop_at;
    std::vector<Region> dag;
    std::vector<Candidate> records;
    std::vector<Vertices> terminal;
    std::vector<Task> pending;
    Indices marks;
    Index epoch = 0;

    void next_epoch() {
        if (++epoch == 0) {
            std::fill(marks.begin(), marks.end(), 0);
            ++epoch;
        }
    }

    // All calls that build one union share an epoch. On overflow the first
    // stop_at distinct vertices are kept until the context is known.
    void add(Label& out, int id) {
        if (out.forbidden) return;
        if (id < 0) {
            out.forbidden = true;
        } else if (marks[id] != epoch) {
            marks[id] = epoch;
            out.ids.push_back(id);
            out.forbidden = out.ids.size() == stop_at;
        }
    }

    void merge(Label& out, const Label& tag) {
        if (tag.forbidden) out.forbidden = true;
        for (int v : tag.ids) {
            if (out.forbidden) break;
            add(out, v);
        }
    }

    void finish(Label& tag, Index node, Index context) {
        if (!tag.forbidden) return;
        if (trial && tag.ids.size() == stop_at)
            records.push_back({node, dag[context].size, std::move(tag.ids)});
        tag.ids.clear();
    }

    Index unite(Indices parts) {
        assert(!parts.empty());
        if (parts.size() == 1) return parts.front();
        int least = order(g), size = 0;
        for (Index x : parts) {
            least = std::min(least, dag[x].least);
            size += dag[x].size;
        }
        dag.push_back({least, size, std::move(parts)});
        return dag.size() - 1;
    }

    // Paper A, section 3. A threshold trial must not return early at h-1.
    int choose_root(const Task& t) {
        if (t.depth == 0) return 0;
        const auto& blocks = t.blocks;
        int best = 0;
        for (int u = 0; u < order(t.q); ++u) {
            if (blocks[u].tag.forbidden) return u;
            if (blocks[u].tag.ids.size() > blocks[best].tag.ids.size()) best = u;
        }
        const auto& p = blocks[best].tag.ids;
        if (!trial && p.size() == static_cast<Index>(limit)) return best;
        next_epoch();
        for (int x : p) marks[x] = epoch;
        auto subset = [&](int u) {
            for (int x : blocks[u].tag.ids) if (marks[x] != epoch) return false;
            return true;
        };
        int w = 0;
        while (w < order(t.q) && subset(w)) ++w;
        if (w == order(t.q)) return best;

        Vertices queue{w};
        std::vector<char> seen(t.q.size());
        seen[w] = true;
        for (Index i = 0; i < queue.size(); ++i) {
            int u = queue[i];
            if (blocks[u].tag.ids.size() == p.size() && subset(u)) return u;
            for (int v : t.q[u]) {
                if (!seen[v]) {
                    seen[v] = true;
                    queue.push_back(v);
                }
            }
        }
        throw std::logic_error("disconnected quotient");
    }

    // At depth h, surviving full components can be isolated by deleting
    // forbidden blocks. Check their boundaries even on a singleton task.
    void sample_terminal(const Task& t) {
        std::vector<char> blocked;
        for (const auto& b : t.blocks) blocked.push_back(b.tag.forbidden);
        for (const auto& part : components(t.q, blocked)) {
            next_epoch();
            Label tag;
            for (int u : part) merge(tag, t.blocks[u].tag);
            for (int u : part)
                for (int v : t.q[u])
                    if (blocked[v]) add(tag, t.blocks[v].real);
            if (tag.ids.size() == stop_at) terminal.push_back(std::move(tag.ids));
        }
    }

    void expand(const Task& t) {
        const auto& q = t.q;
        const int root = choose_root(t);
        Vertices distance(q.size(), -1), queue{root}, index(q.size());
        Graph layers(1);
        distance[root] = 0;
        for (Index i = 0; i < queue.size(); ++i) {
            int u = queue[i];
            for (int v : q[u]) {
                if (distance[v] != -1) continue;
                distance[v] = distance[u] + 1;
                if (distance[v] == order(layers)) layers.emplace_back();
                layers[distance[v]].push_back(v);
                queue.push_back(v);
            }
        }

        // Sweep from deep to shallow. index maps the next deeper layer
        // to component IDs, and the current layer to individual positions.
        std::vector<Block> deep;
        for (int i = order(layers) - 1; i > 0; --i) {
            const auto& layer = layers[i];
            const int width = static_cast<int>(layer.size());
            Graph child(layer.size() + deep.size());
            std::vector<Block> blocks;
            blocks.reserve(child.size());
            for (int j = 0; j < width; ++j) {
                index[layer[j]] = j;
                blocks.push_back(t.blocks[layer[j]]);
            }
            for (auto& b : deep) blocks.push_back(std::move(b));
            deep.clear();

            for (int j = 0; j < width; ++j) {
                int u = layer[j];
                next_epoch();
                Label updated;
                merge(updated, t.blocks[u].tag);
                for (int v : q[u]) {
                    if (distance[v] < i) {
                        add(updated, t.blocks[v].real);
                    } else if (distance[v] == i) {
                        child[j].push_back(index[v]);
                    } else {
                        int z = width + index[v];
                        child[j].push_back(z);
                        child[z].push_back(j);
                    }
                }
                blocks[j].tag = std::move(updated);
            }

            Vertices local(child.size());
            for (const auto& part : components(child)) {
                next_epoch();
                Label inherited;
                Indices parts;
                for (int v : part) {
                    local[v] = static_cast<int>(parts.size());
                    parts.push_back(blocks[v].node);
                    // Newly added neighbors at i-1 will become internal
                    // again. Only the old labels belong to the contraction.
                    if (v < width) {
                        merge(inherited, t.blocks[layer[v]].tag);
                        index[layer[v]] = static_cast<int>(deep.size());
                    } else {
                        merge(inherited, blocks[v].tag);
                    }
                }
                Index region = unite(std::move(parts));
                finish(inherited, region, t.region);
                deep.push_back({-1, region, std::move(inherited)});

                Task next{Graph(part.size()), {}, region, t.depth + 1};
                next.blocks.reserve(part.size());
                for (int v : part) {
                    finish(blocks[v].tag, blocks[v].node, region);
                    next.blocks.push_back(std::move(blocks[v]));
                    auto& neighbors = next.q[local[v]];
                    neighbors = std::move(child[v]);
                    for (int& w : neighbors) w = local[w];
                }
                pending.push_back(std::move(next));
            }
        }
    }

    void run() {
        Indices initial(g.size());
        std::iota(initial.begin(), initial.end(), Index{0});
        Task top{g, {}, unite(std::move(initial)), 0};
        for (int u = 0; u < order(g); ++u)
            top.blocks.push_back({u, static_cast<Index>(u), {}});
        pending.push_back(std::move(top));
        while (!pending.empty()) {
            Task t = std::move(pending.back());
            pending.pop_back();
            if (t.depth > 0) {
                next_epoch();
                Label all;
                for (const auto& b : t.blocks) merge(all, b.tag);
                finish(all, t.region, t.region);
                if (!trial && !all.forbidden && !all.ids.empty())
                    records.push_back({t.region, 0, std::move(all.ids)});
            }
            if (t.depth == limit) {
                if (trial) sample_terminal(t);
            } else if (t.q.size() > 1) {
                expand(t);
            }
        }
    }

    // Laminar sets are identified by (minimum vertex, cardinality).
    // For a probe, keep an occurrence with largest sampled context.
    void compress() {
        stable_count(records, g.size() + 1, [&](const Candidate& c) {
            return dag[c.node].size;
        });
        stable_count(records, g.size(), [&](const Candidate& c) {
            return dag[c.node].least;
        });
        std::vector<Candidate> unique;
        for (auto& c : records) {
            const auto& node = dag[c.node];
            if (!unique.empty()) {
                const auto& prev = dag[unique.back().node];
                if (node.size == prev.size && node.least == prev.least) {
                    if (c.context_size > unique.back().context_size)
                        unique.back() = std::move(c);
                    continue;
                }
            }
            unique.push_back(std::move(c));
        }
        records.swap(unique);
        for (auto& s : terminal) records.push_back({0, 0, std::move(s)});
    }

    // Store one reference per vertex of a candidate, rather than per pair.
    // Each adjacency list is marked only once for all tests at that vertex.
    void filter_cliques() {
        std::vector<Indices> at(g.size());
        for (Index j = 0; j < records.size(); ++j)
            for (int v : records[j].boundary) at[v].push_back(j);
        for (int u = 0; u < order(g); ++u) {
            if (at[u].empty()) continue;
            next_epoch();
            for (int v : g[u]) marks[v] = epoch;
            for (Index j : at[u]) {
                auto& s = records[j].boundary;
                if (std::any_of(s.begin(), s.end(), [&](int v) {
                        return v != u && marks[v] != epoch;
                    })) s.clear();
            }
        }
        records.erase(std::remove_if(records.begin(), records.end(),
            [](const Candidate& c) { return c.boundary.empty(); }), records.end());
    }

    Result reduce() const {
        // Bag 0 is the root. For each original vertex find the smallest
        // retained region containing it by propagating down the union DAG.
        Vertices weight{order(g) + 1};
        Indices owner(dag.size(), 0);
        Graph bags(1);
        for (const auto& c : records) {
            owner[c.node] = bags.size();
            weight.push_back(dag[c.node].size);
            bags.push_back(c.boundary);
        }
        for (Index a = dag.size(); a-- > g.size();) {
            for (Index b : dag[a].parts)
                if (weight[owner[a]] < weight[owner[b]]) owner[b] = owner[a];
        }
        for (int v = 0; v < order(g); ++v) bags[owner[v]].push_back(v);

        Result result;
        std::vector<char> drop(bags.size());
        Index longest = 0;
        for (Index i = 1; i < bags.size(); ++i) {
            const auto& s = records[i - 1].boundary;
            Index parent = 0;
            for (int v : s)
                if (weight[owner[v]] < weight[parent]) parent = owner[v];
            assert(weight[parent] > weight[i] && bags[parent].size() >= s.size());
            // Contract only one containing child per parent (A, section 6).
            if (!drop[parent] && bags[parent].size() == s.size()) {
                drop[parent] = true;
            } else {
                result.separators.push_back(s);
                auto& cut = result.separators.back();
                std::sort(cut.begin(), cut.end());
                longest = std::max(longest, cut.size());
            }
        }
        for (Index j = 0; j < bags.size(); ++j)
            if (!drop[j]) result.atoms.push_back(std::move(bags[j]));

        auto& cuts = result.separators;
        for (Index i = longest; i-- > 0;)
            stable_count(cuts, g.size() + 1, [i](const Vertices& s) {
                return i < s.size() ? s[i] + 1 : 0;
            });
        cuts.erase(std::unique(cuts.begin(), cuts.end()), cuts.end());
        return result;
    }

public:
    Search(const Graph& connected, int bound, Mode mode)
        : g(connected), limit(bound), trial(mode == Mode::threshold),
          stop_at(static_cast<Index>(limit) + (trial ? 0 : 1)), marks(g.size()) {
        for (int u = 0; u < order(g); ++u) dag.push_back({u, 1, {}});
        run();
        compress();
        filter_cliques();
    }

    Vertices witness() const {
        assert(trial);
        if (records.empty()) return {};
        return records.front().boundary;
    }

    Result decomposition() const {
        assert(!trial);
        return reduce();
    }
};

inline Result solve(const Graph& g, int k) {
    // k == 0 is the internal sentinel for unrestricted decomposition.
    Result out;
    Vertices local(g.size());
    for (const auto& part : components(g)) {
        if (part.size() < 3) {
            out.atoms.push_back(part);
            continue;
        }
        Graph sub(part.size());
        for (Index i = 0; i < part.size(); ++i)
            local[part[i]] = static_cast<int>(i);
        for (int v : part)
            for (int w : g[v]) sub[local[v]].push_back(local[w]);

        const int cap = order(sub) - 2;
        int bound = std::min(k, cap);
        if (k == 0) {
            int h = 2;
            while (h <= cap && !Search(sub, h, Mode::threshold).witness().empty()) {
                if (h > cap / 2) {
                    h = cap + 1; // No larger trial can be necessary.
                    break;
                }
                h *= 2;
            }
            bound = h - 1;
        }
        if (bound > 2) bound = std::min(bound, degeneracy(sub) + 1);
        auto r = Search(sub, bound, Mode::bounded).decomposition();
        for (auto& s : r.separators) {
            for (int& v : s) v = part[v];
            std::sort(s.begin(), s.end());
            out.separators.push_back(std::move(s));
        }
        for (auto& bag : r.atoms) {
            for (int& v : bag) v = part[v];
            out.atoms.push_back(std::move(bag));
        }
    }
    return out;
}
} // namespace detail

// Paper A. Enumerate nonempty clique minimal separators of size <= k
// and the maximal k-atoms, independently in each connected component.
[[nodiscard]] inline Result decompose(const Graph& g, int k) {
    if (k < 1) throw std::invalid_argument("k must be positive");
    detail::validate(g);
    return detail::solve(g, k);
}

// Paper B. Full decomposition without a supplied clique number.
[[nodiscard]] inline Result decompose(const Graph& g) {
    detail::validate(g);
    return detail::solve(g, 0);
}

// Return an h-clique (not necessarily a separator), or an empty vector
// certifying that no clique minimal separator has size >= h.
[[nodiscard]] inline Vertices probe(const Graph& g, int h) {
    detail::validate(g);
    if (h < 2 || h > detail::order(g) - 2)
        throw std::invalid_argument("probe requires 2 <= h <= n-2");
    if (detail::components(g).size() != 1)
        throw std::invalid_argument("probe requires a connected graph");
    return detail::Search(g, h, detail::Mode::threshold).witness();
}

} // namespace clique_bfs
#endif
