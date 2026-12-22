import Model
import Specification

namespace CliqueCoverage.Release
open DAG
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

end CliqueCoverage.Release
