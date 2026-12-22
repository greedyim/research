import RouteBound
import ReadoutProof
open CliqueCoverage.Engine
namespace CliqueCoverage.Release

theorem executable (N : Nat) :
    ∃ law : LevelLaw N,
      ∀ (G : Graph (Fin N)) [DecidableRel G.edge]
        (conn : Connected G.edge (fun _ => True)) (s : Fin N) (k : Nat),
        let out := solve G law k conn s
        out.1.Nodup ∧ out.2.Nodup ∧
        (∀ r, r ∈ out.1 ↔ ∃ S, Paper.Target G.vertices G.edge k S ∧ cutList S G.vertices = r) ∧
        (∀ r, r ∈ out.2 ↔ ∃ A, Paper.Atom G.vertices G.edge k A ∧ cutList A G.vertices = r) := by
  exact ⟨levelLaw N,fun _ _ conn s k => output conn s k⟩

theorem oneCall {N q : Nat} {G : Graph (Fin N)} {t : State (Fin N)} {a : Adj q}
    {b : Layout G t a} {l : Labels N q} (h : Encodes b l) (v : Valid G t)
    (k : Nat) (seed : Fin q) :
    let o := decideCall k a l seed (Vector.replicate N false)
    (∃ r, b.id r = o.root ∧ Pick G k t r ∧ BFS G t r (fun x => distance o.wave (b.id x))) ∧
    (∀ j : Fin q, o.wave.dist[j.val] ≠ none) ∧ o.scratch = Vector.replicate N false ∧
    (o.visits = q + slots a (List.finRange q) ∨
      o.visits = 2 * (q + slots a (List.finRange q))) := by
  exact decision h v k seed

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
  let p := project t.R id net
  let o := decideCall k p.adj l seed (Vector.replicate N false)
  let d := fun x => distance o.wave (b.id x)
  obtain ⟨⟨r,_,_,bf⟩,_,_,w⟩ := decision enc v k seed
  let f : ∃ r, BFS G t r d := ⟨r,bf⟩
  obtain ⟨cp,le⟩ := project_bound t.R id net
  obtain ⟨cs,m⟩ := Desc.sweep_cost (Desc.heights b d f) (Desc.arcs p.adj)
  rw [Desc.length_arcs] at cs
  refine ⟨f,Desc.zone_iff b f,cp,cs,m,?_⟩
  have mul := Nat.mul_le_mul_left q m
  have pos := Nat.mul_le_mul_left q (show 1 ≤ q by have := seed.isLt; omega)
  rw [Nat.mul_one] at pos
  rw [Nat.mul_sub,Nat.mul_one] at mul
  rw [Nat.mul_add q q 1,Nat.mul_one]
  unfold d o p at cs mul
  omega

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
  let p := localProject t.R id net
  let o := decideCall k p.adj l seed (Vector.replicate N false)
  let d := fun x => distance o.wave (b.id x)
  obtain ⟨⟨r,_,_,bf⟩,_,_,w⟩ := decision enc v k seed
  let f : ∃ r, BFS G t r d := ⟨r,bf⟩
  obtain ⟨cp,le⟩ := local_bound t.R id net
  rw [net.len] at cp le
  obtain ⟨cs,m,work,query⟩ := Stamp.budget (Desc.heights b d f) (Desc.arcs p.adj)
  rw [Desc.length_arcs] at cs work
  refine ⟨f,Desc.forest_iff b f,query,cp,cs,m,work,?_⟩
  unfold d o p at cs m work
  unfold Stamp.steps at work
  omega

end CliqueCoverage.Release
#print axioms CliqueCoverage.Release.executable
#print axioms CliqueCoverage.Release.oneCall
#print axioms CliqueCoverage.Release.scanBudget
#print axioms CliqueCoverage.Release.forestBudget
