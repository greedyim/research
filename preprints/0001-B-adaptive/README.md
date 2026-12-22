# [Clique Decomposition Without a Supplied Clique Number](article.pdf)

0001-B · v0.2 · 22 December 2026 · Unrefereed

We compute a full decomposition in O(ωm + ω²n) time without knowing the clique number ω. A threshold test returns an h-clique or certifies that no clique minimal separator has size at least h. This establishes the polynomial dependence on ω conjectured by Coudert and Ducoffe. The stronger O(m + ω²n) bound does not follow.

The proof depends on the search, laminarity and running-time arguments in [0001-A, v0.2](../0001-A-clique-bfs/article.pdf).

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
@misc{math0001Bv02,
  title = {{Clique Decomposition Without a Supplied Clique Number}},
  year = {2026},
  url = {https://github.com/greedyim/research/blob/main/preprints/0001-B-adaptive/article.pdf},
  note = {Mathematics preprint 0001-B, version 0.2, 22 December 2026}
}
```

## Version note

Version 0.2 uses section-based theorem numbering, linked references and separate source files. This manuscript is issued without a byline. ChatGPT assisted with mathematical arguments, drafting, literature searches and computational work.
