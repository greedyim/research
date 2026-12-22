# [Clique Minimal Separators of Bounded Size via Breadth-First Search](article.pdf)

0001-A · v0.3 · 22 December 2026 · Unrefereed

We enumerate all nonempty clique minimal separators of size at most k and compute the maximal k-atoms in deterministic O(km + k²n) time. This answers Ducoffe's bounded-size question. The search recovers all but at most one full component per target, then removes spurious boundaries by contracting edges of a tree decomposition.

This is the main paper of [family 0001](../../CONTENTS.md#family-0001). [0001-B](../0001-B-adaptive/article.pdf) extends it to the case of unknown clique number.

## Formal verification and versions

[Lean project](../../lean/0001-A/README.md) · [Theorem statement](../../lean/0001-A/Challenge.lean) · [Scope and limitations](../../lean/0001-A/AUDIT.md)

Version 0.3 replaces the subtree argument in Lemma 6.1 with direct region and sibling arguments. It adds a comparison bound and describes the machine-checked results. The overall asymptotic bounds are unchanged.

[Version 0.2 PDF](versions/v0.2/article.pdf) · [Version 0.2 source](https://github.com/greedyim/research/tree/ee33b3ab53be3e17ab12223449f3ece097d2d395/preprints/0001-A-clique-bfs/build/source)

## Build

In this directory, use pdfLaTeX and BibTeX from a full TeX Live distribution.

```sh
cd build/source
pdflatex -halt-on-error main.tex
bibtex main
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
cp main.pdf ../../article.pdf
```

[Main source](build/source/main.tex) · [Bibliography](build/source/references.bib) · [C++17 implementation](../../implementations/0001/README.md) · [Verification](../../verification/0001/README.md) · [History](../../history.md)

## Citation

```bibtex
@misc{math0001Av02,
  title = {{Clique Minimal Separators of Bounded Size via Breadth-First Search}},
  year = {2026},
  url = {https://github.com/greedyim/research/blob/main/preprints/0001-A-clique-bfs/article.pdf},
  note = {Mathematics preprint 0001-A, version 0.3, 22 December 2026}
}
```

## Version note

Version 0.2 uses section-based theorem numbering, linked references and separate source files. This manuscript is issued without a byline. ChatGPT assisted with mathematical arguments, drafting, literature searches and computational work.
