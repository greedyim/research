import Model
import Readout
import Specification

namespace CliqueCoverage.Release
open DAG Engine
variable {V : Type}

theorem certified (G : Graph V) (conn : Connected G.edge (AllV V))
    (k : Nat) (hk : 1 ≤ k) (start : V) (E : Paper.Edges G.edge) :
    letI : Nonempty V := ⟨start⟩
    Nonempty (Levels G k start E.rows) ∧
    ∀ L : Levels G k start E.rows,
      let ordered := (savedCuts L).map (encode G)
      let rows := uniqueCuts G.vertices.length k ordered
      rows.Nodup ∧
      (∀ row, row ∈ rows ↔ ∃ S, Paper.Target G.vertices G.edge k S ∧ encode G S = row) ∧
      (∀ row, row ∈ rows → row.Pairwise (· < ·)) ∧
      (savedBags L).Nodup ∧ (∀ A, A ∈ savedBags L ↔ Paper.Atom G.vertices G.edge k A) ∧
      extended L ≤ 8*(k*E.rows.length) + 56*(k*k*G.vertices.length) ∧
      ∀ raw, Paper.Reordered raw ordered →
        (raw.map fun r => (Paper.orderIDs r).1) = ordered ∧
        2 * Paper.comparisons raw ≤ k*(k-1)*(G.vertices.length - 1) := by
  sorry

theorem executable (N : Nat) :
    ∃ law : LevelLaw N,
      ∀ (G : Graph (Fin N)) [DecidableRel G.edge]
        (conn : Connected G.edge (fun _ => True)) (s : Fin N) (k : Nat),
        let out := solve G law k conn s
        out.1.Nodup ∧ out.2.Nodup ∧
        (∀ r, r ∈ out.1 ↔ ∃ S, Paper.Target G.vertices G.edge k S ∧ cutList S G.vertices = r) ∧
        (∀ r, r ∈ out.2 ↔ ∃ A, Paper.Atom G.vertices G.edge k A ∧ cutList A G.vertices = r) := by
  sorry

theorem oneCall {N q : Nat} {G : Graph (Fin N)} {t : State (Fin N)} {a : Adj q}
    {b : Layout G t a} {l : Labels N q} (h : Encodes b l) (v : Valid G t)
    (k : Nat) (seed : Fin q) :
    let o := decideCall k a l seed (Vector.replicate N false)
    (∃ r, b.id r = o.root ∧ Pick G k t r ∧ BFS G t r (fun x => distance o.wave (b.id x))) ∧
    (∀ j : Fin q, o.wave.dist[j.val] ≠ none) ∧ o.scratch = Vector.replicate N false ∧
    (o.visits = q + slots a (List.finRange q) ∨
      o.visits = 2 * (q + slots a (List.finRange q))) := by
  sorry

theorem scanBudget {N q : Nat} {G : Graph (Fin N)} {t : State (Fin N)}
    [DecidablePred t.R] (net : Network G) (id : Fin N → Fin q)
    {b : Layout G t (project t.R id net).adj} {l : Labels N q}
    (enc : Encodes b l) (v : Valid G t) (k : Nat) (seed : Fin q) :
    let p := project t.R id net
    let o := decideCall k p.adj l seed (Vector.replicate N false)
    let d := fun x => distance o.wave (b.id x)
    ∃ f : ∃ r, BFS G t r d,
      let index := Desc.sweep (Desc.heights b d f) (Desc.arcs p.adj)
      let z := index.last
      (∀ (j : Fin q) (x y : Fin N), zone G t d j.val x y ↔
        high t d j.val x ∧ high t d j.val y ∧ Desc.together index j (b.id x) (b.id y)) ∧
      p.visits = net.rows.length ∧ z.checks = slots p.adj (List.finRange q) ∧
      z.merges ≤ q-1 ∧
      p.visits + o.visits + z.checks + q*z.merges ≤ 4*net.rows.length + q*(q+1) := by
  sorry

theorem forestBudget {N q : Nat} {G : Graph (Fin N)} {t : State (Fin N)}
    [DecidablePred t.R] (net : Local G t.R) (id : Fin N → Fin q)
    {b : Layout G t (localProject t.R id net).adj} {l : Labels N q}
    (enc : Encodes b l) (v : Valid G t) (k : Nat) (seed : Fin q) :
    let p := localProject t.R id net
    let o := decideCall k p.adj l seed (Vector.replicate N false)
    let d := fun x => distance o.wave (b.id x)
    ∃ f : ∃ r, BFS G t r d,
      let z := Stamp.build (Desc.heights b d f) (Desc.arcs p.adj)
      let L := slots p.adj (List.finRange q)
      (∀ (j : Fin q) (x y : Fin N), zone G t d j.val x y ↔
        high t d j.val x ∧ high t d j.val y ∧
        Stamp.root z.forest j.val (b.id x) = Stamp.root z.forest j.val (b.id y)) ∧
      (∀ (j : Nat) (x : Fin q), 0 < (Stamp.lookup z.forest j x).2 ∧
        (Stamp.lookup z.forest j x).2 ≤ q.log2 + 1) ∧
      p.visits = volumeAt t.R G ∧ z.checks = L ∧ z.merges ≤ q-1 ∧
      z.probes ≤ L * (2 * (q.log2+1)) ∧
      p.visits + o.visits + z.checks + z.probes + 6*z.merges ≤
        4*volumeAt t.R G + 8*q + L * (2 * (q.log2+1)) := by
  sorry

end CliqueCoverage.Release
