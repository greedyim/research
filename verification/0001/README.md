# Computational checks for family 0001

[Bounded search](../../preprints/0001-A-clique-bfs/article.pdf) · [Adaptive search](../../preprints/0001-B-adaptive/article.pdf) · [Japanese instructions](../../translations/ja/verification.md)

[C++17 implementation and cross-checks](../../implementations/0001/README.md#reproduce-the-checks)

Use Python 3.12 in this directory. These scripts use the standard library. Leave assertions enabled. The recursive reference implementation is intended for checking the algorithms. Large inputs can hit recursion or memory limits.

## Examples

```sh
python clique_bfs.py --pieces < example.txt
python probe.py < example_adaptive.txt
```

The first input starts with n m k, the second with n m. Both list m undirected edges with zero-based endpoints. The first swaps vertices 0 and 4 in Figure 4 of paper A and returns {1,2,4}. The second preserves the figure's numbering and returns {0,1,2}.

## Eight vertices

```sh
python sweep.py 4
python monitor.py
```

Both runs end with PASS. Processing order and timing can vary. The first argument to sweep.py sets the worker count. Compare with [sweep.log](sweep.log) and [monitor.log](monitor.log).

| Check | Scope | Count |
|---|---|---:|
| Bounded outputs | 12,346 classes, 8 starts, 6 bounds | 592,608 |
| Adaptive outputs | 12,346 classes, 8 starts | 98,768 |
| Threshold responses | 11,117 connected classes, 8 roots, 5 thresholds | 444,680 |
| Recursive calls observed | 11,117 connected classes, 1 root, 6 bounds and 5 thresholds | 1,281,617 |

The independent oracle restores one vertex of a deleted clique at a time to test minimality for a fixed pair. It constructs reference atoms by enumerating maximal cliques in the graph of inseparable pairs. Each choice of first vertex has one seeded adjacency order. For a threshold call, a positive witness must be a clique of the requested size. A negative result excludes clique minimal separators of at least that size. The instrumentation in monitor.py relies on the source layout of the checked algorithms. Revisit the insertion points after edits.

The representative list is included. To regenerate it with GNU C++17, run the following and compare with [coverage.log](coverage.log). Bit j(j-1)/2+i represents edge i,j for i less than j, starting at bit zero.

```sh
g++ -O3 -std=c++17 classes.cpp -o classes
./classes > regenerated.txt 2> regenerated.log
cmp masks8.txt regenerated.txt
cmp coverage.log regenerated.log
```

## Earlier experiments

```sh
python clique_bfs.py --test
python exhaustive7.py
python run.py
```

Recorded outputs appear in [checks.log](checks.log), [extra.log](extra.log) and [run.log](run.log), respectively.
