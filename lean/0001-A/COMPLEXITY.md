# Counting work across the executable recursion

This note concerns the connected Lean solver for 0001-A. Let n be the number of vertices, M = 2m the number of directed edge records in the simple input graph, and K = min(k,n). A job is an occurrence in the actual recursive list. Its region R can overlap other regions in the same list. All sums below count occurrences, including repeated visits to the same original vertex.

## The result and the obstruction

[The checked statements](Verified.lean) separate two very different costs.

* `searchBudget` bounds directed quotient slots over all expanded jobs by KM. It bounds the selected BFS and descending forest operations by K times a quantity linear in n and M log(n+1).
* `rowMultiplicity` gives an exact identity for the local lists of the children. `pathBudget` proves that these lists alone have quadratic total length on a path at depth one, even for k = 1.
* `maskBudget` bounds allowances for repeated scans, including the scans used to evaluate forbidden labels. Its proof also verifies the trace of hash table misses against the original function.

For fixed positive k, these results rule out a linear bound on the number of local records enumerated by the present Lean algorithm on paths. The fast algorithm in the paper uses different data structures. No claim about its performance follows from this lower bound.

## Which jobs are counted?

[SearchCost.lean](SearchCost.lean) defines an executable replay. `expanded law k r xs` concatenates the first r levels starting at xs, using the solver's own `spawn` and preserving order. The root is at depth zero.

* The solver expands the first k levels. These form `calls`.
* It inspects one additional frontier for candidates. Filtering the replay of k+1 levels by the solver's own `candidate` gives exactly the solver's candidate list, including order and multiplicity.
* Each child omits the parent's BFS root and is a nonempty subset of its parent. Thus depth n and all subsequent lists are empty. The cap K applies to nonempty expansions. It gives no bound on the overhead of iterating an empty list when k is very large.

The counters are a separate replay so that normal execution avoids the cost of auditing. The proofs work for every inhabitant of the proof-only `LevelLaw`. Computed distances and root selection are fixed by the executable.

## Sibling charges and quotient slots

Write q for a job's block count and L for the total length of its directed quotient adjacency lists, with multiplicity.

[JobBudget.lean](JobBudget.lean) proves that the least-vertex test selects at most one child for each state. Each child charges a floor block to a nonroot block of its parent. Distinct children have distinct charges. Separately omit one floor block from every child. A remaining block on the floor charges itself, and a deeper block charges the distinguished floor of its component one threshold higher. The latter is precisely the block omitted at that higher threshold. The existing local injection in [Charges.lean](Charges.lean) applies to the distances computed in this call. This gives two inequalities for each parent p.

$$
|\mathrm{children}(p)| \le q_p-1,
\qquad
\sum_{u\in\mathrm{children}(p)} (q_u-1) \le q_p-1.
$$

Consequently each positive depth has at most n−1 jobs. At every depth the sum of q−1 is at most n−1 and the sum of q is at most 2n.

[EdgeBudget.lean](EdgeBudget.lean) equates L with the number of original directed records whose endpoints are active and in different blocks. If such a record survives in a child, the child's threshold must be the smaller of its two endpoint distances in the parent. The child is uniquely determined by that threshold and one endpoint. Induction gives at most one occurrence per directed input record per depth. Two different original edges that project to the same pair of blocks are counted separately. Thus the sum of L at a depth is at most M.

## Summing measured operations

Let D = floor(log₂ n)+1. The per-job core counter adds the following quantities.

* The BFS counter counts processed blocks and adjacency slots, with at most two passes.
* The forest counter counts one merge test per slot and actual node inspections in the two endpoint lookups.
* A successful merge receives an allowance of six array accesses for weight comparison and joining.

[SearchBound.lean](SearchBound.lean) combines [the lookup proof](ForestProof.lean) with the sibling and slot bounds. Per job and over the whole expanding schedule, respectively, the inequalities are

$$
C_p \le 2q_p+6(q_p-1)+(3+2D)L_p,
$$

$$
\sum_p C_p \le K\bigl(10n+(3+2D)M\bigr).
$$

This counter leaves projection and mask scans separate. In particular, the logarithmic factor multiplies surviving quotient slots, even when many input edges lie inside contracted blocks.

## Why the source list costs more

Each job stores all directed input records whose source is in its region. Call the length A. [RowMultiplicity.lean](RowMultiplicity.lean) proves that an active vertex x belongs to exactly d(x) children, one for each threshold from 1 to its BFS distance. This uses both coverage and uniqueness. Exchanging the two finite sums yields

$$
\sum_{u\in\mathrm{children}(p)} A_u
= \sum_{x\in R_p} \deg_G(x)\, d_p(x).
$$

Lean writes the right side as a sum over directed records, contributing zero for an inactive source. Degrees are those of the original graph. A vertex at distance h forces a lower bound of h². At the last step of a descending BFS path the two directions of one edge contribute h and h−1. Removing those two records leaves all lower steps available, giving the induction.

On a path whose vertices are numbered consecutively, at least one endpoint is at distance at least (n−1)/2 from any root. For k positive the first child frontier is inspected. Its total length A₁ satisfies

$$
(n-1)^2 \le 4A_1, \qquad A_1 \le 2n(n-1).
$$

[Examples.lean](Examples.lean) checks the following counts at k = 2. An endpoint root produces suffixes, and their lengths in directed records are consecutive odd numbers. The nine-vertex path illustrates the difference between source records and quotient slots.

| Vertices | Seed | Children | Source records | Quotient slots | Cache misses |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 0 | 0 | 0 | 0 |
| 5 | 0 | 4 | 16 | 6 | 7 |
| 9 | 0 | 8 | 64 | 14 | 15 |
| 9 | 4 | 8 | 32 | 12 | 14 |

## Repeated scans

Over all inspected jobs the sum of A is at most M + min(k,n−1)(n−1)M. This counts list lengths once. The following allowances count additional uses.

[MaskBudget.lean](MaskBudget.lean) proves that replaying the hit and miss branches of `fill` returns its exact final map for every predicate, input list and initial map. For an initially empty map and active vertices, the missed keys are pairwise distinct block IDs. This gives at most q evaluations, irrespective of the values returned by the predicate.

| Allowance | Definition | Aggregate upper bound |
| --- | --- | --- |
| Local list uses | (3 + misses) A per inspected job | min(k+1,n) · 5nM |
| Parent contact scans | A per child of an expanded job | K · (n−1)M |

The three base allowances are list construction, the candidate boundary scan and quotient projection. The estimate deliberately includes projection at the terminal frontier and a flag allowance at the root. The two bounds are proved for these accounting functions. The counters model logical record visits. They do not count hash collisions, machine instructions or allocation.

## Scope and reproduction

The total word RAM running time and peak space of the executable remain open. Further work must address the construction of overlapping lists, scans over vertices, representative selection, all subsequent threshold queries, label and hash table operations, candidate processing and atom reconstruction. Improving the forest alone cannot remove the path obstruction.

Run these commands from this directory with Lean 4.37.0. The last command needs the sandbox facilities described in the [README](README.md).

```sh
lake build Verified clique
lake env lean Examples.lean
python3 check_cli.py --full --sample --families
sh check.sh
```
