# Manuscript map

1 family  /  2 manuscripts

[Overview PDF](overview.pdf) · [History](history.md)

- [0001 · Clique minimal separators](#family-0001) — Graph algorithms

## Family 0001

**Clique minimal separators** · Graph algorithms

Can we decompose a graph along every clique minimal separator of size at most k in time linear in the graph size with a polynomial dependence on k? A common BFS root for many unknown components gives a positive answer. A second paper uses this search to compute the unrestricted decomposition.

### [0001-A · Clique Minimal Separators of Bounded Size via Breadth-First Search](preprints/0001-A-clique-bfs/article.pdf)

We enumerate all nonempty clique minimal separators of size at most k and compute the maximal k-atoms in deterministic O(km + k²n) time. This answers Ducoffe's bounded-size question. The search recovers all but at most one full component per target, then removes spurious boundaries by contracting edges of a tree decomposition.

v0.3 · 2026-12-22 · Unrefereed · [Source and citation](preprints/0001-A-clique-bfs/README.md)

592,608 bounded output comparisons on eight vertices. Lean verifies connected-case outputs and selected event bounds.

### [0001-B · Clique Decomposition Without a Supplied Clique Number](preprints/0001-B-adaptive/article.pdf)

We compute a full decomposition in O(ωm + ω²n) time without knowing the clique number ω. A threshold test returns an h-clique or certifies that no clique minimal separator has size at least h. This establishes the polynomial dependence on ω conjectured by Coudert and Ducoffe. The stronger O(m + ω²n) bound does not follow.

v0.2 · 2026-12-22 · Unrefereed · [Source and citation](preprints/0001-B-adaptive/README.md)

98,768 adaptive output comparisons and 444,680 threshold calls. No formal proof.

Depends on [0001-A](preprints/0001-A-clique-bfs/article.pdf).

[Implementation](implementations/0001/README.md)

[Verification materials](verification/0001/README.md)
