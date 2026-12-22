# Clique BFS in Lean 4

Formalization of the search and reduction in [0001-A, v0.3](../../preprints/0001-A-clique-bfs/article.pdf), with duplicate-free output and a bound on selected search and postprocessing events. [日本語](README.ja.md)

## Verified reference program

[Verified.lean](Verified.lean) adds eight theorems to the original mathematical proof. `Release.executable` proves that [solve](Readout.lean) returns exactly the separators and atoms on any nonempty connected graph on Fin N, for every natural k including zero. Both lists are duplicate-free. Each set is listed in the graph's vertex order. `Release.oneCall` proves root selection, distance correctness, scratch restoration and the exact number of block and adjacency visits in the BFS passes.

With Lean 4.37.0 on the path, run these commands in this directory.

```sh
lake build clique
.lake/build/bin/clique < ../../verification/0001/example.txt
lake env lean Examples.lean
python3 check_cli.py
```

The two output lines for this example are

```text
[[1, 2, 4]]
[[0, 1, 2, 3, 4], [1, 2, 4, 5]]
```

[Main.lean](Main.lean) reads n, m, k followed by m unordered pairs of zero-based vertex IDs. The CLI starts at 0, ignores repeated edges and rejects loops, invalid endpoints, empty graphs and disconnected inputs. The parser and printing code are outside the formal theorem. Run `python3 check_cli.py --full` to compare with exhaustive set and pair tests through five vertices for k from 0 through 3.

### How this program works

1. [Packing](Packing.lean) numbers blocks by their first active member and constructs adjacency and label tables by [routing directed records from active sources](LocalEdges.lean) to quotient edges or boundary lists.
2. [Chooser](Chooser.lean) uses a maximum label P. When an outside label exists and the size shortcut does not apply, an auxiliary BFS finds the nearest occurrence of P. [ChoiceProof](ChoiceProof.lean) handles entry at a nonrepresentative vertex.
3. [Frontier](Frontier.lean) computes distances using an array and two successive layers. [WaveProof](WaveProof.lean) proves that a block enters the frontier only once, including with parallel edges. Each BFS visits q blocks and reads exactly the sum of adjacency-list lengths. A call makes one or two passes.
4. [Stamped](Stamped.lean) records one threshold on each parent link in a weighted union forest. [Refinement](Refinement.lean) proves agreement with every snapshot of the earlier sweep. [ZoneIndex](ZoneIndex.lean) transfers the answers to the original graph. [BlockCodes](BlockCodes.lean) stores one number per vertex in each child. [ClassFlags](ClassFlags.lean) justifies sharing a forbidden decision across the class. [Traversal](Traversal.lean) connects this recursion to the simultaneous coverage theorem.
5. [SideIndex](SideIndex.lean) computes a component partition for each tested deletion. [Readout](Readout.lean) checks for two full components and reuses the partition when dividing pieces into atoms. [ReadoutProof](ReadoutProof.lean) proves both directions for both lists against the cut formulation.

[Release.forestBudget](Verified.lean) proves the threshold equivalence and a logarithmic bound on node inspections per lookup. The projected list length is the degree sum of the active vertices. The previous `scanBudget` theorem remains available for the snapshot specification. See [the accounting and measurements](SWEEP.md). Neither the per-call estimate nor the separate paper ledger bounds total time or space for this executable.

[The recursive analysis](COMPLEXITY.md) counts the solver's actual jobs with multiplicity. Across at most K = min(k,n) nonempty expansion levels, the BFS and forest counters are O(K(n + m log(n+1))). Each directed input edge survives in at most one quotient per depth. By contrast the children of one job copy the outgoing records of x exactly d(x) times, where d is the parent's BFS distance on active vertices. Even a path forces quadratic total local list length at depth one. The note gives the exact bounds on repeated list scans and the remaining gaps in a total runtime proof.

Run `python3 check_cli.py --full --sample --families` for 3,332 definition-based cases, five malformed or unsupported inputs and six larger path and fan cases through order 128.

## Main theorem

Read [Challenge.lean](Challenge.lean), [Specification.lean](Specification.lean) and [the statement audit](AUDIT.md) first. [Solution.lean](Solution.lean) proves `CliqueCoverage.Release.certified`. It supplies the search layers, proves both output specifications for any complete layers, and bounds the event ledger. [Canonical.lean](Canonical.lean) connects arbitrary within-row order to the canonical encoding with at most (n−1)k(k−1)/2 insertion-sort comparisons across all surviving edges. For metadata see [formalization.yaml](formalization.yaml).

The proof uses the shared definitions in [Model.lean](Model.lean) and the graph primitives in [CliqueCoverage.lean](CliqueCoverage.lean). The independent cut formulation and its equivalence proof are part of the same project. External review is still needed.

## Result

For a finite nonempty connected simple undirected graph and a natural number k, the mathematical search followed by the reduction returns exactly

* the nonempty cliques of size at most k that minimally separate some pair of vertices, and
* the inclusion-maximal vertex sets whose pairs cannot be separated by deleting a clique of size at most k disjoint from the pair.

The first statement is equality of sets of separators. Repeated intersections denote a single element of the set. See `CliqueCoverage.exact_with_bounds` in [Indexing.lean](Indexing.lean). It applies to **every** contraction policy selecting exactly one eligible child whenever possible. A concrete mathematical policy and the proof that it exists are in [Reduction.lean](Reduction.lean). The simpler `exact_outputs` uses that policy. The graph is connected throughout, so an empty separator is impossible.

The list-level conclusion is about **lists**, including multiplicity. Start with [Ledger.lean](Ledger.lean), theorem `end_to_end`, and [Concrete.lean](Concrete.lean), theorem `numbered_exact`. The latter certifies a list of strictly increasing zero-based ID lists, with each separator present exactly once. The atom theorem concerns a duplicate-free list of vertex sets.

## Mathematical event ledger

Start with [ExtendedCost.lean](ExtendedCost.lean), theorem `CliqueCoverage.DAG.checked_reduction`. It uses the contraction table built by a left-to-right scan. It returns duplicate-free separator rows in canonical vertex order and a duplicate-free list of atoms. Its input is a complete family of mathematical search layers. The order of the records within a layer is arbitrary. See [RecordTest.lean](RecordTest.lean), theorem `buffer_log`, for equality of the list from the bounded buffer and the list used by the reduction.

| File | Proof obligation |
| --- | --- |
| [UnionDAG.lean](UnionDAG.lean) | Follow deeper components until the vertex's own layer, recover its old block and descend to a singleton. Every proper arc decreases cardinality. |
| [Metadata.lean](Metadata.lean) | A call's parts are nonempty as a family, pairwise disjoint and cover its region. Their sizes add and their least vertex indices combine by minimum. |
| [Propagation.lean](Propagation.lean) | A single sweep computes exact vertex owners for any ID type satisfying the coverage, inclusion and order conditions. Includes a numerical propagation kernel. |
| [Owners.lean](Owners.lean) | Construct a valid schedule, reconstruct the bags, and find parents by scanning owners of boundary vertices. |
| [FirstChoice.lean](FirstChoice.lean) | The first eligible child at each parent is selected. The saved cuts and bags agree with the abstract reduction. |
| [SweepTags.lean](SweepTags.lean) | On the current layer update one old label. A deeper block inherits only old labels. A discarded virtual neighbor forbids the result. |
| [Buffer.lean](Buffer.lean) | One epoch with a membership table, a list and a count. Repeated IDs do not consume capacity. The (k+1)st distinct vertex or any poison event discards the result. |
| [Regroup.lean](Regroup.lean) | Capping intermediate unions is exact. The proof allows overlap, repetitions, arbitrary order and k = 0. Links the buffer to layer updates. |
| [RecordTest.lean](RecordTest.lean) | Combine one stored tag from each block and recover the original acceptance test and record sequence. |
| [ExtendedCost.lean](ExtendedCost.lean) | Bounds for the additional events and a combined theorem with the concrete choice of contractions. |

### Counting the additional operations

For a nonempty connected graph, let n be its number of vertices, m the length of the complete list with one orientation per undirected edge, and k ≥ 1. All inequalities refer to logical events. The extended ledger adds two terms to the earlier ledger below.

| Quantity | Bound |
| --- | --- |
| Union arcs, including repeated proper arcs | n + 2k(n−1) |
| DAG and parent processing | 19nk |
| Label reads and directed edge scan allowance | 4km + 12k²n |
| Combined ledger | 8km + 56k²n |

The DAG count includes a visit per block, one bucket pass with n+1 buckets, one relaxation per proper arc, vertex assignments, node and child visits, and boundary lookups. The label count reserves two reads of each stored tag and one of each constituent's inherited tag, plus both orientations of each live edge. It may charge work avoided by short-circuiting. The terms intentionally overlap with earlier allowances. The numerical coefficients have no interpretation as machine instruction counts.

### Representation and limits

The graph of unions uses vertex sets as semantic IDs. A one-part union reuses its part. A counting pass on decreasing source size gives a topological order. The public C++ header uses separate allocation IDs and scans them in reverse creation order. The generic sweep theorem allows separate IDs. The proof that the actual C++ allocator and loops implement this model remains open. The buffer uses a fresh logical mark table for each union. It does not model wraparound of the timestamp counter or the runtime of functional table updates. The layer lemmas assume BFS distances and valid components provided by the existing mathematical search.

## Replay

Use Lean 4.37.0 and the standard library. Run `lake build Verified` for the proof alone. On Linux with Bubblewrap installed and unprivileged user namespaces enabled, run

```sh
sh check.sh
```

The script copies the sources to a clean directory and runs `lake comparator --paranoid`. The nine deliberate placeholders are confined to Challenge.lean. The solution uses only `propext`, `Classical.choice` and `Quot.sound`. The local release run used the no-sandbox option on the project's own sources because its environment blocked network namespace setup. All six kernels accepted. The published script keeps sandboxing enabled.

## Proof map

| File | Main results |
| --- | --- |
| [CliqueCoverage.lean](CliqueCoverage.lean) | Sections 2–4. Root choice, BFS descent, preservation, at most one missed full component, existence of the search, exact recovery of boundary labels. |
| [Regions.lean](Regions.lean) | Lemma 5.1. All generated regions are nested or disjoint. Disjoint clean regions have no edge between them. Connectivity lifts from quotients to original vertices. |
| [Bags.lean](Bags.lean) | Inclusion links, nonempty owner sets, bag intersections, pair separation and containment of any nonempty inseparable set in a bag. |
| [Reduction.lean](Reduction.lean) | Section 6. Selected chains terminate uniquely. Unselected intersections persist. Retained bags and remaining intersections are exact. |
| [Charges.lean](Charges.lean) | Section 7. Recursive charging of blocks and calls to original vertices, unique survival of an original edge at a given depth. |
| [Bounds.lean](Bounds.lean) | Cardinality bounds for arbitrary finite packings, existence of complete enumerations, sum of edge and label-slot counts. |
| [Indexing.lean](Indexing.lean) | Key uniqueness, owner uniqueness, bag occurrences, edge coverage, parent lookup by boundary owners, size test for contraction, bag count and the combined correctness theorem. |
| [Radix.lean](Radix.lean) | Stable buckets, least-significant-first radix sorting and adjacent deduplication with faithful keys. |
| [LaminarCount.lean](LaminarCount.lean) | The bound 2n−1 for arbitrary distinct generated regions. |
| [Lists.lean](Lists.lean) | Deduplication of regions, clique filtering and output lists for a complete catalog. |
| [Trace.lean](Trace.lean) | Reading a complete catalog from the search layers, one base occurrence per call. |
| [Work.lean](Work.lean) | Costs of passes, column comparisons, clique checks, bag and separator entries. |
| [Ledger.lean](Ledger.lean) | A joint bound for the selected events and exact lists. |
| [Concrete.lean](Concrete.lean) | An executable final deduplication stage and its application to numbered separators. |

Two short arguments from this development now appear in Section 6 of v0.3. For an inseparable set, choose a smallest region meeting it. The entire set lies in the region or on its boundary. No member inside belongs to a smaller region, so that bag contains the set. For a contracted full component, the parent bag equals its boundary S. A vertex owned by the parent touches another full component. That component lies in a sibling with boundary S. Only one child is selected, so this second edge survives. See `Safe.in_bag` and `alternate_edge`.

## Counting convention

A search occurrence includes its entire history. Different seeds in the same component yield the same child. A child has a vertex on its lowest layer, so equal child states from the same parent cannot come from different layer indices. Distinct histories count separately.

Write n for the number of original vertices and m for the length of the original edge list, with one fixed orientation per undirected edge. An edge is tracked by its original endpoints even after contraction. At positive depth there are at most n−1 calls and at most 2(n−1) blocks. At any depth there are at most m surviving edges, and the sum of the numbers of blocks minus one per call is at most n−1. The two vertex budgets pay separately for the distinguished block and the other blocks. A deep block uses the bottom representative of its zone one level deeper, precisely the block omitted from that zone's ordinary charges.

For any complete enumerations of the layers, `volume_bound` gives

```text
sum over depths 0 through k of (edge occurrences + k × block occurrences)
    ≤ (k+1) × (m + 2kn).
```

This counts one unit per edge and k label slots per block. The definition accepts a list of original endpoint pairs as the accounting domain. Supply the graph's edge list to count all edges. The theorem also works for a restricted list, in which case only those edges are counted.

## Postprocessing

Before the clique filter, omit the root and compress by (first vertex, cardinality). There are at most k(n−1) input records and 2(n−1) distinct records. To see the second bound, split the ambient region at a maximal proper member A. Every strict member lies in A or is disjoint from it. Recurse on A and its complement and count the ambient set at most once. Reinsert the root to obtain the sharper bound for proper regions.

One reference per boundary vertex suffices. Testing all ordered pairs, including diagonal slots, costs at most 2(n−1)k² probes. The abstract row test is equivalent to the clique predicate. The filter is allowed to stop at the first failed test in an implementation.

For k ≥ 1, the theorem `ledger_bound` proves

```text
ledger ≤ 4km + 25k²n.
```

The ledger sums the earlier volume, two radix-and-compaction stages, row references, full boundary probes, an allowance of two marks per input edge, and vertex entries of both output lists. A radix pass charges one scatter and gather per row and one visit per bucket. An adjacent comparison charges the number of columns up to and including the first differing column, or the full key length. This count treats each key digit as available. The mathematical definition of a digit may scan a list. The theorem makes no claim that executing these Lean definitions has this cost.

## Executable example

After importing Concrete, the following expression evaluates to [[0], [0,2,4], [1], [1,3]].

```lean
#eval CliqueCoverage.uniqueCuts 5 3 [[1,3],[0,2,4],[1],[1,3],[0],[0,2,4],[1]]
```

The first two arguments are the vertex count and maximum row length. Use IDs below the vertex count. The function deduplicates equal rows. Supply each set in canonical order. The proof of `numbered_exact` uses the enumeration of original vertices as this order. Four executable checks are included. Out-of-range digits and overly long rows violate the preconditions of `uniqueCuts_spec`.

## Scope

The model uses classical choice to define the search, vertex predicates to describe regions, and local BFS distance conditions. This classical model is distinct from the executable reference program above. The propagation, label buffer, first-hit table and final radix kernels can execute on concrete types. Ten guard checks exercise the propagation, buffer and radix routines.

Insertion-sort comparisons are bounded separately. The extended ledger omits low-level allocation, table initialization, construction of canonical vertex lists, internal sorting of each boundary, and full loop and memory accounting. Word-RAM time and space, equivalence to C++ or Python, disconnected preprocessing and paper 0001-B remain open. The paper-to-model correspondence merits independent review. This Lean development was produced with ChatGPT assistance.

### More examples

After importing the modules, try

```lean
#eval CliqueCoverage.DAG.labelIDs 2 [some 4,some 7,some 4]
#eval CliqueCoverage.DAG.labelIDs 2 [some 4,some 7,some 8]
#eval CliqueCoverage.DAG.pushIDs [4,2,3] [0,0,0,1,2,0] [(5,3),(5,2),(4,0),(4,1),(4,2),(3,0),(3,1)] [0,1,2]
```

The results are `some [7,4]`, `none` and `[1,1,2]`. Buffer order is immaterial. The numerical propagation example uses weights, initial IDs, arcs in propagation order, and the requested leaves. Supply valid indices.
