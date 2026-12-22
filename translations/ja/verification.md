# 検証の再現

Python 3.12、標準ライブラリのみ。以下はリポジトリ直下の `verification/0001` で実行する。検査に assert を使うため、最適化オプションと PYTHONOPTIMIZE を無効にする。

## 例題

```sh
python clique_bfs.py --pieces < example.txt
python probe.py < example_adaptive.txt
```

上限指定版は先頭行が n m k、適応版は n m。続く m 行は0始まりの無向辺。自己ループと重複辺は除く。前者は図1の0と4を交換しており、分離集合は {1,2,4}。後者は元の番号を保ち、分離集合は {0,1,2}。大きな入力では再帰の深さに注意する。

## 8頂点の照合

```sh
python sweep.py 4
python monitor.py
```

両方の最終行に PASS が出ることを確認する。照合用の記録は [sweep.log](../../verification/0001/sweep.log) と [monitor.log](../../verification/0001/monitor.log)。並列実行の順序により中間集計と実行時間は変わる。

| 検査 | 範囲 | 記録した件数 |
|---|---|---:|
| 上限指定版の列挙と分解 | 12,346同型類 × 先頭頂点8通り × k が1～6 | 592,608 |
| 適応版の列挙と分解 | 12,346同型類 × 先頭頂点8通り | 98,768 |
| しきい値判定 | 11,117連結同型類 × 根8通り × h が2～6 | 444,680 |
| 内部検査で観測した再帰呼出し | 11,117連結同型類、各1根、上限6通りとしきい値5通り | 1,281,617 |

比較用の independent.py は、削除した頂点を一つずつ戻して同一の頂点対が再びつながるかを判定する。分解片は分離不能な頂点対からなるグラフの極大クリークとして計算する。しきい値判定がクリークを返す場合は大きさと全辺を検査し、None の場合はサイズ h 以上のクリーク極小分離集合が存在しないことを調べる。各先頭頂点について隣接順は固定シードで1通り選ぶ。全順序の検査はしていない。

monitor.py はソースに観測処理を挿入して境界ラベルや候補の被覆を検査する。コードを変更したときは挿入位置を再確認する。これらの検査は計算量の測定や形式証明には該当しない。

## 同型代表の再生成

代表データ masks8.txt を同梱した。再生成には GNU g++ と C++17 を使う。頂点 i < j の辺を下位から j(j−1)/2+i ビット目に置く。生成時の被覆数は [coverage.log](../../verification/0001/coverage.log) に収録した。

```sh
g++ -std=c++17 -O3 classes.cpp -o classes
./classes > regenerated.txt 2> regenerated.log
cmp masks8.txt regenerated.txt
```

## 本文と補遺の先行実験

```sh
python clique_bfs.py --test
python exhaustive7.py
python run.py
```

順に [checks.log](../../verification/0001/checks.log)、[extra.log](../../verification/0001/extra.log)、[run.log](../../verification/0001/run.log) に対応する。
