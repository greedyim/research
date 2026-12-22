"""Check the compiled Lean program against definitions and explicit graph families."""
from itertools import combinations
from pathlib import Path
from subprocess import run
import json
import random
import sys
import time

HERE = Path(__file__).resolve().parent
PROGRAM = HERE / ".lake/build/bin/clique"


def subsets(items):
    for i in range(len(items) + 1):
        for t in combinations(items, i):
            yield frozenset(t)


def component(edges, vertices, x):
    visited = {x}
    while True:
        expanded = visited | {y for y in vertices if any((z, y) in edges for z in visited)}
        if expanded == visited:
            return visited
        visited = expanded


def reference(vertices, edges, k):
    cuts, separated = set(), set()
    for s in subsets(vertices):
        if len(s) > k or any((x, y) not in edges for x, y in combinations(s, 2)):
            continue
        for x, y in combinations(vertices - s, 2):
            if y in component(edges, vertices - s, x):
                continue
            separated.add(frozenset((x, y)))
            if s and all(y in component(edges, vertices - t, x) for t in subsets(s) if t != s):
                cuts.add(s)
    safe = [a for a in subsets(vertices) if not any(p <= a for p in separated)]
    return cuts, {a for a in safe if not any(a < b for b in safe)}


def check(n, es, k):
    vertices = frozenset(range(n))
    edges = set(es) | {(y, x) for x, y in es}
    if component(edges, vertices, 0) != vertices:
        return 0
    data = f"{n} {len(es)} {k}\n" + "".join(f"{x} {y}\n" for x, y in es)
    proc = run([PROGRAM], text=True, input=data, capture_output=True, check=True, timeout=30)
    lines = proc.stdout.splitlines()
    assert len(lines) == 2
    for line, expected in zip(lines, reference(vertices, edges, k)):
        rows = json.loads(line)
        assert all(r == sorted(set(r)) for r in rows)
        assert len(rows) == len(expected) and set(map(frozenset, rows)) == expected, (data, rows, expected)
    return 1


def sampled():
    """Exercise larger cuts, mixed densities, input permutations and repeated arcs."""
    rng = random.Random(163)
    count = 0
    for n in range(6, 11):
        for trial in range(12):
            order = list(range(n))
            rng.shuffle(order)
            tree = {tuple(sorted((order[i], order[rng.randrange(i)]))) for i in range(1, n)}
            extra = {e for e in combinations(range(n), 2) if rng.randrange(4) < trial % 4}
            edges = sorted(tree | extra)
            rng.shuffle(edges)
            x, y = edges[0]
            for k in (1, 2, 3, 5):
                count += check(n, edges + [(y, x), (x, y)], k)
    return count


def families():
    """Check all rows by closed formulas beyond the subset oracle's range."""
    for n in (32, 64, 128):
        for first, name in enumerate(("path", "fan")):
            edges = [(i, i + 1) for i in range(n - 1)]
            if first:
                edges.extend((0, i) for i in range(2, n))
            data = f"{n} {len(edges)} 2\n" + "".join(f"{x} {y}\n" for x, y in edges)
            start = time.perf_counter()
            proc = run([PROGRAM], text=True, input=data, capture_output=True, check=True, timeout=180)
            elapsed = time.perf_counter() - start
            cuts, bags = map(json.loads, proc.stdout.splitlines())
            hub = [0] if first else []
            assert sorted(cuts) == [hub + [i] for i in range(1 + first, n - 1)]
            assert sorted(bags) == [hub + [i, i + 1] for i in range(first, n - 1)]
            print(name, n, len(cuts), len(bags), f"{elapsed:.4f} s", flush=True)


def main(limit):
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    count = 0
    for n in range(1, limit + 1):
        for es in subsets(list(combinations(range(n), 2))):
            for k in range(4):
                count += check(n, es, k)
    example = [(4,1), (4,2), (4,0), (4,5), (1,2), (1,3), (1,5), (2,3), (2,5), (3,0)]
    for k in range(4):
        count += check(6, example, k)
    if "--sample" in sys.argv:
        count += sampled()
    for bad in ["0 0 1", "2 0 1", "2 1 1 0 0", "2 1 1 0 2", "2 1 1 0"]:
        assert run([PROGRAM], input=bad, text=True, capture_output=True, timeout=5).returncode == 1
    print(f"{count} connected cases matched and five invalid inputs were rejected")


if __name__ == "__main__":
    main(5 if "--full" in sys.argv else 4)
    if "--families" in sys.argv:
        families()
