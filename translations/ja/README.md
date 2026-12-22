# 幅優先探索によるクリーク極小分離集合の全列挙と分解

[PDF](clique_bfs_ja.pdf) · [XeLaTeX](clique_bfs_ja.tex) · [実験の再現](../../verification/0001/README.md)

XeLaTeX と Noto Serif CJK JP、Noto Sans CJK JP を用意し、このディレクトリで次を実行する。図の PDF は同梱している。図を再生成する場合に限り ReportLab を導入して先に `python figures.py` を実行する。ページ総数の表示は10に固定している。

```sh
xelatex -halt-on-error clique_bfs_ja.tex
xelatex -halt-on-error clique_bfs_ja.tex
```

日本語の解説版は英語原稿と節の構成が異なる。引用には [0001-A の英語原稿](../../preprints/0001-A-clique-bfs/README.md) と [0001-B の英語原稿](../../preprints/0001-B-adaptive/README.md) を使用する。

[補遺と文献のメモ](0001-B.md) · [計算機検証](verification.md)
