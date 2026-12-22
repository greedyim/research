# Clique minimal separators and atoms in C++17

[Single header](clique_bfs.hpp) · [Command-line program](main.cpp) · [Bounded algorithm](../../preprints/0001-A-clique-bfs/article.pdf) · [Adaptive algorithm](../../preprints/0001-B-adaptive/article.pdf)

Copy `clique_bfs.hpp` into your project. The header uses the C++17 standard library and needs no linking step or Python runtime. The search uses an explicit stack and processes disconnected graphs component by component.

## Example

Two triangles sharing the edge {1, 2} have one clique minimal separator. The two triangles are the atoms when the size limit is 2.

```cpp
#include "clique_bfs.hpp"
#include <iostream>

int main() {
    clique_bfs::Graph g{{1, 2}, {0, 2, 3}, {0, 1, 3}, {1, 2}};
    auto bounded = clique_bfs::decompose(g, 2);
    auto full = clique_bfs::decompose(g);
    for (const auto& s : bounded.separators) {
        for (int v : s) std::cout << v << ' ';
        std::cout << '\n';
    }
    std::cout << full.atoms.size() << " atoms\n";
}
```

Changing the limit to 1 leaves a single atom containing all four vertices.

## Interface

All names below are in the namespace `clique_bfs`.

| Call | Result | Time bound from the papers |
|---|---|---|
| `decompose(g, k)` | All nonempty clique minimal separators of size at most k, and all maximal k-atoms | $O(km+k^2n)$ |
| `decompose(g)` | All nonempty clique minimal separators and all atoms, with no supplied clique number | $O(\omega m+\omega^2 n)$ |
| `probe(g, h)` | An h-clique, or an empty vector certifying no clique minimal separator has size at least h | $O(hm+h^2n)$ |

Here n counts vertices, m counts edges, and $\omega$ is the clique number. The bounds refer to the word RAM analysis in the manuscripts. The implementation caps the final bounded search at the component order minus two and uses the degeneracy bound $d+1$ when the limit exceeds two.

- `Graph` is `std::vector<std::vector<int>>`. Use zero-based vertices with fewer than `INT_MAX` vertices. List both directions of each undirected edge exactly once. Loops, duplicate neighbors, asymmetric lists and out-of-range neighbors are rejected.
- Both overloads of `decompose` return a `Result` with fields `separators` and `atoms`, each a vector of vertex lists in the original numbering. Each separator appears once, with strictly increasing vertex IDs. Atom order, vertex order within atoms and the order of separators are unspecified.
- A separator is minimal for at least one pair of vertices. A maximal k-atom is a maximal vertex set in one component in which no pair can be separated by a clique of size at most k disjoint from the pair. Atoms may overlap. Isolated vertices produce singleton atoms. An empty graph gives two empty lists.
- The bounded overload requires k at least 1. Only `probe` requires a connected graph and $2\le h\le n-2$. Its witness need not separate anything. An empty result does not exclude arbitrary h-cliques. Use `decompose(g)` for full decomposition.
- Invalid graph structure or parameters throw `std::invalid_argument`. An unsupported vertex count throws `std::length_error`. The API takes the graph by const reference.

## Command line

From this directory, compile and run the repository examples.

```sh
c++ -std=c++17 -O2 -Wall -Wextra -Wpedantic main.cpp -o clique-bfs
./clique-bfs --pieces < ../../verification/0001/example.txt
./clique-bfs --adaptive --pieces < ../../verification/0001/example_adaptive.txt
```

The first line is `n m k` by default or `n m` with `--adaptive`. Follow it with m pairs `u v`, listing each undirected edge **once**. The program builds both adjacency lists. It prints one separator per line. With `--pieces` it appends the line `# pieces` and one atom per line. The bounded example swaps vertex IDs 0 and 4 in the paper, so the two examples print separators `1 2 4` and `0 1 2` respectively.

## Reproduce the checks

Run `bash tests/run.sh` with a C++17 compiler, Python 3.12, Bash and standard Unix utilities. Set `CXX` to select a compiler. The [smoke tests](tests/smoke.cpp) alone require only C++17.

```sh
c++ -std=c++17 -O2 tests/smoke.cpp -o smoke
./smoke
```

The [test generator](tests/cases.py) uses the existing [independent pair-based oracle](../../verification/0001/independent.py). It supplies input graphs, permutations and expected sets to the [C++ checker](tests/sweep.cpp). The checker retains multiplicities and verifies each threshold witness against the actual input edges. It accepts a negative response only when the independent separator list has no member of size at least h.

| Input family | Bounded | Adaptive | Threshold calls |
|---|---:|---:|---:|
| 12,346 eight-vertex isomorphism classes, each vertex first | 592,608 | 98,768 | 444,680 |
| 1,000 seeded random and planted graphs on 3 to 15 vertices | 6,854 | 1,000 | 4,344 |

The eight-vertex run uses one seeded adjacency order per first vertex. It does not exhaust all tie choices. These finite checks passed with GCC 14.2.0 and Python 3.12. They test outputs and do not establish asymptotic bounds or a general proof.
