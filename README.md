# research

This collection brings together English mathematics preprints, proof arguments and computational checks. A numbered family groups papers that address the same mathematical question. Each paper has a stable identifier, a version, source files and its own citation.

**[Overview PDF](overview.pdf)** · **[Manuscript map](CONTENTS.md)** · **[History](history.md)** · [Adding a result](MAINTAINING.md)

## 0001 · Clique minimal separators

How quickly can we decompose a graph along all clique minimal separators of size at most $k$? The first paper answers a question posed by Ducoffe in 2016. The second removes the need to supply the clique number for full decomposition.

| Paper | Result | Materials |
|---|---|---|
| [0001-A · Clique Minimal Separators of Bounded Size via Breadth-First Search](preprints/0001-A-clique-bfs/article.pdf) | $O(km+k^2n)$ for enumeration and maximal $k$-atoms | [Source and citation](preprints/0001-A-clique-bfs/README.md) |
| [0001-B · Clique Decomposition Without a Supplied Clique Number](preprints/0001-B-adaptive/article.pdf) | $O(\omega m+\omega^2n)$ without knowing $\omega$ | [Source and citation](preprints/0001-B-adaptive/README.md) |

**[Verified Lean reference solver](lean/0001-A/README.md)** · **[C++17 library and CLI](implementations/0001/README.md)** · [Single header](implementations/0001/clique_bfs.hpp) · [Reproduce the computations](verification/0001/README.md) · [Japanese explanatory notes](translations/ja/README.md)

## How to read this collection

The mathematical claims and novelty statements appear in the papers. The [catalogue](CONTENTS.md) records proof dependencies and the checks performed for each manuscript. A passing finite test does not establish a general theorem. [Lean proofs for 0001-A](lean/0001-A/README.md) cover the connected-case outputs and selected operation counts. The [statement audit](lean/0001-A/AUDIT.md) explains what remains outside the proof, including full RAM complexity and the C++ implementation. Neither paper has been independently refereed.

The first family was developed in dialogue with ChatGPT. The work included problem formulation, algorithm design, proofs, literature review, implementation and tests. Each manuscript records AI assistance. This independent collection follows the organizational example of [OpenAI/math](https://github.com/openai/math).

## Corrections and citation

Please identify a paper by ID and version when reporting an earlier result, a counterexample or a gap. A minimal graph instance, the relevant lemma or a precise citation is particularly useful. Cite the individual preprint using the BibTeX in its directory. The [history](history.md) records changes in claims, dependencies and status.
