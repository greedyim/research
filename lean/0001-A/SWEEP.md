# Threshold connectivity in the Lean solver

The solver answers many connectivity queries on one quotient graph. It now stores one forest with threshold labels on its parent links. [The snapshot implementation](Descending.lean) remains an executable specification for the proof. The CLI builds the [forest](Stamped.lean) directly. Publication of the earlier measurements and their code is preserved in [the previous revision](https://github.com/greedyim/research/blob/5faa470366f140c7771202308635f0e24e7988da/lean/0001-A/SWEEP.md).

## What needs to be stored?

Let d be the BFS distance on q quotient blocks. Put each directed adjacency slot (u,v) in the bucket at min(d(u),d(v)). Process buckets from high to low. After bucket j the processed slots are exactly those with both endpoints at height at least j. A connectivity query must also check the two endpoint heights. An isolated low vertex would otherwise be declared connected to itself.

When two components meet at height i, attach the lighter root to the heavier one and record i on the new link. Initially every block has weight one. The surviving root receives the sum of the two weights. All earlier links stay in place. To answer a query at height j, follow parent links with label at least j. Stop at a root or just before crossing a link with smaller label. No path compression is needed.

For example, consider a three-vertex path of heights 0, 1, 2. The link made at height 1 joins blocks 1 and 2. The link made at height 0 brings block 0 into that component. A lookup at height 1 ignores the latter link even after both links have been installed. Equal-height links are always included as a complete bucket.

## Why one forest suffices

1. [ForestProof](ForestProof.lean) proves conservation of total root weight and a doubling inequality along every parent link, including links inherited from earlier operations. For q positive, a lookup inspects at most D = floor(log₂ q) + 1 nodes, including the last node. The fuel bound is sufficient for termination at a real stopping point. [Examples](Examples.lean) includes a balanced eight-block tree attaining four inspections.
2. A link at i leaves all answers at j > i unchanged. On the current partition it redirects exactly one old root. [Refinement](Refinement.lean) proves that equality of roots coincides with equality of labels in the snapshot algorithm, with no constraint on representative names. The induction compares every completed threshold and the current partition separately.
3. [ZoneIndex](ZoneIndex.lean) transfers the equivalence to original vertices. [SideIndex](SideIndex.lean) uses the single-batch version for deletion components. Both paths to the output use the forest. A completed threshold index contains a vector of q nodes and three counters. This statement concerns the stored index alone.

## Local edge lists and the operation bound

The shared [adjacency table](LocalEdges.lean) stores one row per vertex. A job enumerates vertices to select active sources R, then concatenates their outgoing rows. This keeps the exterior neighbors needed for labels. The number of records projected is exactly

$$
M_R = \sum_{x\in R}\deg_G(x)=2|E(G[R])|+|\delta_G(R)|.
$$

The Lean statement uses the degree sum. The last equality is the elementary double count for a simple undirected graph. For example, vertices 2 and 3 on a path of order 5 contribute four directed records. Two go to external neighbors. Discarding those two would change both labels.

[Release.forestBudget](Verified.lean) assumes a valid state, a local edge list, an encoded layout and a seed. Let L denote directed quotient slots with multiplicity. Its counts for one call are as follows.

| Counter | Meaning | Bound |
| --- | --- | --- |
| P | Source records visited by projection | M<sub>R</sub> exactly |
| B | BFS block and slot visits | q+L or 2(q+L) |
| C | Merge tests in the forest | L exactly |
| F | Node inspections in the two endpoint lookups per test | at most 2LD |
| U | Successful merges | at most q−1 |

Allow six further array accesses per successful merge for two weight reads in the comparison, two in the join and two updates. Since L is at most the degree sum, Lean checks

$$
P+B+C+F+6U \le 4M_R+8q+2LD.
$$

The earlier [Release.scanBudget](Verified.lean) still verifies the separate full-network snapshot version, whose merge charge was qU. With a linear number of local records and quotient slots the new bound is O(q log(q+1)). On dense inputs, charging the worst-case lookup depth for every slot can give a larger upper bound than the earlier estimate.

The bound excludes building the source table, scanning vertices to select sources, bucket construction, later queries, masks, child assembly, label processing, output and allocation. Each later single-root query has its own D bound. [The recursion analysis](COMPLEXITY.md) bounds aggregate BFS and forest construction counters, local list lengths and mask scan allowances. The total number of later queries remains outside that analysis. A vector update in this accounting is a logical update. No assertion about compiler-level copying is required.

## Child classes and forbidden labels

[BlockCodes](BlockCodes.lean) proves an invariant stronger than validity inside R. Every reached job has a global equivalence on original vertices, and each class lies entirely inside or entirely outside R. For a child at height i, vertices strictly above i in R receive their forest root number at i+1. The remaining vertices keep their old codes shifted by q. The two ranges are disjoint. Equality of these new numbers agrees with the mathematical merge relation for all pairs, including inactive vertices. This replaces a per-child table of N² truth values with N natural numbers.

[ClassFlags](ClassFlags.lean) proves that the forbidden predicate is constant on these classes and false on inactive vertices. The solver computes it at the first active member of a class and reuses the result via a hash map. Inherited virtual contacts use the parent's local edges. Boundary and label masks use the corresponding active sources. Multiple classes can still scan the same local records. The formal proof covers the returned decisions and leaves hash table running time outside the count.

## One partition per tested deletion

For a bounded clique S, [SideIndex](SideIndex.lean) labels the components of G minus S. A component is full when every vertex in S has a neighbor in it. Two full components certify minimality for a pair of witnesses, since restoring any one deleted vertex connects them. In the other direction a minimal witness pair forces both its components to be full. See `pair_full` and `two_iff` in [ReadoutProof](ReadoutProof.lean).

For each accepted S, reuse those labels to split a current piece A. For every component meeting A outside S, keep the part of A in that component together with A intersected with S. If A lies in S, keep A unchanged. Every subset of A inseparable by S survives in at least one retained part. Each retained part is inseparable by S. Induction preserves both facts for all accepted separators. Finally keep inclusion-maximal pieces and remove duplicates.

## Reproduction

Build both revisions with Lean 4.37.0. Run these commands in this directory with a clean temporary worktree for the baseline.

```sh
previous=$(mktemp -d)
git worktree add --detach "$previous" 5faa470366f140c7771202308635f0e24e7988da
(cd "$previous/lean/0001-A" && lake build clique)
lake build clique
lake env lean Examples.lean
python3 check_cli.py --full --sample --families
python3 compare_cli.py "$previous/lean/0001-A/.lake/build/bin/clique" --families
git worktree remove "$previous"
```

[compare_cli.py](compare_cli.py) checks both output lists against exact formulas on every run. It alternates which binary runs first. The table reports median wall time over three fresh processes per binary on one Linux host, including process startup and I/O, excluding the oracle. The start vertex is 0 and k is 2. The fan joins vertex 0 to every other vertex of a path starting at 0.

| Graph | Vertices | Previous (s) | Updated (s) | Ratio |
| --- | ---: | ---: | ---: | ---: |
| Path | 32 | 0.06461 | 0.01173 | 5.5× |
| Fan | 32 | 0.05042 | 0.00969 | 5.2× |
| Path | 64 | 0.80229 | 0.05997 | 13.4× |
| Fan | 64 | 0.84832 | 0.05450 | 15.6× |
| Path | 128 | 10.02750 | 0.35654 | 28.1× |
| Fan | 128 | 10.47686 | 0.40739 | 25.7× |

These results measure the combined changes. They do not isolate individual optimizations or establish asymptotic performance. Both families are sparse. Dense inputs and larger k can behave differently.

### Larger exact families

The `--families` option checks all output rows at k = 2 on paths and fans of orders 32, 64 and 128. On the path the separators are the internal vertices and the atoms are the edges. On the fan every separator must contain the hub 0, since it joins all remaining vertices. Deleting the hub leaves a path on vertices 1 through n−1. Add the hub to each internal singleton and each edge of this shorter path to obtain the separators and atoms, respectively.

At order 128 the updated binary returned 126 separators and 127 atoms on the path, and 125 separators and 126 atoms on the fan. The exhaustive subset oracle is confined to the smaller tests.
