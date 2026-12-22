"""Compare two Lean CLI binaries on small graphs with a definition-based oracle."""
import argparse
import json
import statistics
import subprocess
import time
from itertools import combinations
from pathlib import Path

from check_cli import PROGRAM, reference


def cases():
    for n in (7, 9):
        path = [(i, i + 1) for i in range(n - 1)]
        yield "path", n, path
        yield "fan", n, path + [(0, i) for i in range(2, n)]
        if n == 7:
            yield "cycle", n, path + [(0, n - 1)]
            yield "complete", n, list(combinations(range(n), 2))


def measure(binary, data, expected):
    start = time.perf_counter()
    proc = subprocess.run([binary], input=data, text=True, capture_output=True,
                          check=True, timeout=60)
    elapsed = time.perf_counter() - start
    lines = proc.stdout.splitlines()
    if len(lines) != 2:
        raise ValueError(f"invalid output from {binary}")
    for line, target in zip(lines, expected):
        rows = json.loads(line)
        if (any(r != sorted(set(r)) for r in rows) or len(rows) != len(target)
                or set(map(frozenset, rows)) != target):
            raise ValueError(f"incorrect output from {binary} for {data}")
    return elapsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("current", type=Path, nargs="?", default=PROGRAM)
    args = parser.parse_args()
    print("graph n k baseline_s current_s")
    for name, n, edges in cases():
        k = 2
        data = f"{n} {len(edges)} {k}\n" + "".join(f"{x} {y}\n" for x, y in edges)
        expected = reference(frozenset(range(n)), set(edges) | {(y, x) for x, y in edges}, k)
        times = [[], []]
        for order in ((0, 1), (1, 0), (0, 1)):
            for i in order:
                binary = (args.baseline, args.current)[i].resolve()
                times[i].append(measure(binary, data, expected))
        print(name, n, k, *(f"{statistics.median(t):.5f}" for t in times), flush=True)


if __name__ == "__main__":
    main()
