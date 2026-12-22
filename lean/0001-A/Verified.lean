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

end CliqueCoverage.Release
#print axioms CliqueCoverage.Release.executable
#print axioms CliqueCoverage.Release.oneCall
