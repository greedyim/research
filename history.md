# History

## 23 December 2026 · Aggregate costs and a path lower bound for 0001-A

Four further [Lean results](lean/0001-A/COMPLEXITY.md) cover the recursive schedule, repeated local lists, paths and mask scans. Quotient slots sum to at most twice the input edge count per depth. A source occurs in exactly as many children as its BFS distance, forcing quadratic list volume on paths. The implementation, paper and word RAM claim are unchanged.

## 23 December 2026 · Weighted union forest for 0001-A

The [Lean solver](lean/0001-A/SWEEP.md) shares one forest across all threshold queries, projects only edges with active sources and caches decisions by block. The fifth checked target proves the graph-level equivalence, logarithmic lookup bound and per-call accounting. The paper and the C++ and Python solvers are unchanged.

## 23 December 2026 · Descending sweep for 0001-A

The [Lean solver](lean/0001-A/SWEEP.md) now shares threshold partitions across child queries and reuses deletion components for both outputs. The fourth checked target proves snapshot correctness and a per-call bound on selected operations. The paper and its word RAM claim are unchanged.

## 22 December 2026 · Executable Lean solver for 0001-A

The [reference program](lean/0001-A/README.md) now computes both outputs from a connected input. The new theorems prove exact output membership, absence of duplicates, and precise BFS visitation counts. The reference implementation uses finite scans and a different postprocessing algorithm. The asymptotic claim in v0.3 still concerns the fast algorithm in the paper.

## 22 December 2026 · 0001-A v0.3 · Lean verification

[Paper A](preprints/0001-A-clique-bfs/article.pdf) adopts a smallest-region argument for atoms and a sibling argument for surviving separators. The [Lean development](lean/0001-A/README.md) verifies both connected-case outputs, a bound on selected operations and the comparison count for a boundary sorter. The word RAM claim is unchanged. Paper B and the C++ implementation are unchanged.

## 22 December 2026 · C++17 implementation of family 0001

The [single-header library and CLI](implementations/0001/README.md) implement bounded and adaptive decomposition and expose the threshold test from paper B. Both algorithms were checked against the independent pair-based oracle on all eight-vertex isomorphism classes and on 1,000 further inputs. The manuscripts remain at v0.2.

## 22 December 2026 · v0.2 · First public version

[Family 0001](CONTENTS.md#family-0001) is available in the [research repository](https://github.com/greedyim/research). Both English manuscripts use an anonymous 11-point article layout, separate section files and a BibTeX bibliography. Paper A includes four TikZ figures. The theorem numbers and cross-references have changed. The mathematical claims and verification data are unchanged.

## 22 December 2026 · Initial draft · v0.1

[Family 0001](CONTENTS.md#family-0001) contains two English manuscripts. Paper A addresses bounded separators. Paper B uses the search in A to obtain full decomposition without a supplied clique number. The accompanying materials include source files, independent output comparisons, internal checks and Japanese notes.

The six-vertex example corrects an earlier working note. Vertex 5 has external label {0} in the region {1, 2, 5}. The correction leaves the selected root and resulting decomposition unchanged.

Version 0.1 was a working draft. The first public version is v0.2.
