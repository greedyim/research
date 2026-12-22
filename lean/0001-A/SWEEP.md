# Reusing connected components in the Lean solver

The implementation has two opportunities to share work. During recursion, many queries use different thresholds of one BFS. During output, both minimality and atom recovery query the same vertex deletion. The two indices have different lifetimes.

## One descending sweep per parent

Let the current quotient have q blocks, BFS distance d and L directed adjacency slots. Store each slot (u,v) in the bucket at min(d(u),d(v)). Start with singleton blocks. Process buckets in decreasing order, merging endpoint classes and saving the label vector after each bucket.

After bucket j, a slot has been processed exactly when both endpoints have distance at least j. Thus the partition is the least equivalence containing the slots of the induced quotient, with isolated low blocks. A lookup must check both heights. Equality of IDs alone would incorrectly admit a low block queried against itself.

[PartitionProof](PartitionProof.lean) proves the merge invariant. [SweepProof](SweepProof.lean) proves the least-equivalence statement and the operation counts. [ZoneIndex](ZoneIndex.lean) lifts the partition through a quotient with possibly many vertices in each block. Its diameter lemma justifies q buckets. [Recursive](Recursive.lean) uses the table for the parent’s leader tests, each child's region at height j and the deeper components at j+1.

### A bound with a precise unit

[Release.scanBudget](Verified.lean) starts with a directed network of M records, a valid state, an encoding of the projected layout and a seed. It uses the distances produced by the actual BFS routine. Let P count projected input records visited, B count BFS block and slot visits, C count merge tests, and U count effective merges.

* [Routing](Routing.lean) and [RouteBound](RouteBound.lean) give P = M and L plus the number of raw boundary entries at most M. Each record has at most one destination.
* [ChoiceProof](ChoiceProof.lean) gives B equal to q+L or twice that number.
* The descending sweep gives C = L, even with repeated slots, and U at most q−1. A successful merge maps a vector of length q. Each such merge removes exactly one used class label.

Consequently the following bound holds for one call.

$$
P+B+C+qU \le M+2(q+L)+L+q(q-1)
\le 4M+q(q+1).
$$

For the network constructed from a simple undirected graph, M counts both orientations of each edge. The theorem allows repetitions and uses the actual record count. It also proves the zone equivalence at every threshold in range.

These units exclude bucket construction, representative selection, masks, label processing, memory management, child construction and output. A fresh projection scans the original network at each job. Quick-find can map q entries per effective merge and the snapshots can occupy quadratic space. The theorem gives no aggregate running time or space guarantee for the CLI.

## Representative and neighbor tables

[Packing](Packing.lean) passes a single list of representatives to all rank lookups when building a block ID table. In [Recursive](Recursive.lean), `neighbors` marks the destinations of directed records whose sources satisfy a predicate. The correctness proof uses the network membership equivalence. Region boundaries, block labels and contact with an exterior virtual vertex use three specializations of that one operation. The mask lives in a cached object so repeated queries can reuse it. A separate mask can still require a new scan of the entire network. These scans are outside the projection counter.

## One partition per tested deletion

For a bounded clique S, [SideIndex](SideIndex.lean) labels the components of G minus S. A component is full when every vertex in S has a neighbor in it. Two full components certify minimality for a pair of witnesses, since restoring any one deleted vertex connects them. In the other direction a minimal witness pair forces both its components to be full. See `pair_full` and `two_iff` in [ReadoutProof](ReadoutProof.lean).

For each accepted S, reuse those labels to split a current piece A. For every component meeting A outside S, keep the part of A in that component together with A intersected with S. If A lies in S, keep A unchanged. Every subset of A inseparable by S survives in at least one retained part. Each retained part is inseparable by S. Induction preserves both facts for all accepted separators. Finally keep inclusion-maximal pieces and remove duplicates.

## Reproduction

Build both revisions with Lean 4.37.0. Run these commands in this directory with a clean temporary worktree for the baseline.

```sh
previous=$(mktemp -d)
git worktree add --detach "$previous" cca237d1c008a4cde60584c955d076eedbc1dc15
(cd "$previous/lean/0001-A" && lake build clique)
lake build clique
lake env lean Examples.lean
python3 check_cli.py --full --sample --families
python3 compare_cli.py "$previous/lean/0001-A/.lake/build/bin/clique"
git worktree remove "$previous"
```

[compare_cli.py](compare_cli.py) checks both binaries against the independent subset and pair oracle on every run. It alternates which binary runs first. The table reports median wall time over three fresh processes per binary on one Linux host, including process startup and I/O, excluding the oracle. The start vertex is 0 and k is 2. The fan joins vertex 0 to every other vertex of a path starting at 0.

| Graph | Vertices | Previous (ms) | Updated (ms) |
| --- | ---: | ---: | ---: |
| Path | 7 | 601.44 | 5.00 |
| Fan | 7 | 342.79 | 4.16 |
| Cycle | 7 | 426.15 | 4.51 |
| Complete | 7 | 97.30 | 5.15 |
| Path | 9 | 4718.01 | 8.27 |
| Fan | 9 | 3384.39 | 6.62 |

These small examples measure the combined changes, including caching adjacency for input validation. Startup and scheduling can dominate the shorter runs. They do not isolate individual optimizations or establish asymptotic performance.

### Larger exact families

The `--families` option checks all output rows at k = 2 on paths and fans of orders 32, 64 and 128. On the path the separators are the internal vertices and the atoms are the edges. On the fan every separator must contain the hub 0, since it joins all remaining vertices. Deleting the hub leaves a path on vertices 1 through n−1. Add the hub to each internal singleton and each edge of this shorter path to obtain the separators and atoms, respectively.

At order 128 the updated binary returned 126 separators and 127 atoms on the path, and 125 separators and 126 atoms on the fan. One local run took 11.90 and 12.44 seconds respectively. These are single runs with an explicit family oracle. The exponential subset oracle is confined to the smaller tests.
