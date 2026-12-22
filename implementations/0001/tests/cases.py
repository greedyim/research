"""Generate independent expected results for tests/sweep.cpp on stdout."""
import argparse
from pathlib import Path
import random
import sys

DATA = Path(__file__).resolve().parents[3] / "verification" / "0001"
sys.path.insert(0, str(DATA))
from independent import read, shuffle, truth


def write_case(key, graph, roots, rng):
    data, connected = truth(graph)
    tokens = [key, len(graph), int(connected), len(roots)]

    def add(values):
        tokens.append(len(values))
        tokens.extend(values)

    for cuts, atoms in data.values():
        add(cuts)
        add(atoms)
    for root in roots:
        adj, original = shuffle(graph, root, rng)
        add(original)
        for row in adj:
            add(row)
    print(" ".join(map(str, tokens)))


def eight():
    masks = list(map(int, (DATA / "masks8.txt").read_text().split()))
    if len(masks) != 12346 or len(set(masks)) != 12346:
        raise ValueError("expected 12,346 representatives")
    print(len(masks))
    for mask in masks:
        write_case(mask, read(mask), range(8), random.Random(524273 + mask))


def random_cases():
    print(1000)
    for key in range(1000):
        rng = random.Random(451001 + key)
        n = rng.randrange(3, 16)
        graph = [[] for _ in range(n)]
        # Alternate unrestricted graphs with graphs having a planted
        # separating clique, some of which require multiple doublings.
        size = rng.randrange(1, n - 1) if key % 2 else 0
        density = rng.uniform(0.05, 0.85)
        for u in range(n):
            for v in range(u):
                if size and v >= size and u == n - 1:
                    continue
                planted = v < size and (u <= size or u == n - 1)
                if planted or rng.random() < density:
                    graph[u].append(v)
                    graph[v].append(u)
        write_case(key, graph, [rng.randrange(n)], rng)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random", action="store_true")
    args = parser.parse_args()
    (random_cases if args.random else eight)()
    print(-1)
