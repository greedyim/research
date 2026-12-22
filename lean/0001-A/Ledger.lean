import Work

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}

open CliqueCoverage.RowSort
variable [Nonempty V] {start : V} {edges : List (V × V)} {pick : ChoiceRel V}

-- Aggregate selected events only. This is not an instruction count.
-- Two directed marks per undirected edge allow a full adjacency sweep.
theorem compression_work (conn : Connected G.edge (AllV V))
    (L : ∀ d, Layer G k start d edges) (hk : 1 ≤ k) :
    sortCost (G.vertices.length + 1) (regionKeys G) (logRows L) ≤
      10 * (G.vertices.length * k) := by
  have b := sort_bound (region_fits (log_catalog L).seen)
  have pos := List.length_pos_of_mem (G.covers start)
  have le := Nat.le_mul_of_pos_right G.vertices.length hk
  have count : (logRows L).length ≤ G.vertices.length * k := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (record_bound conn L) (Nat.mul_le_mul_left k (Nat.sub_le _ _))
  change sortCost _ _ _ ≤ 2 * _ at b
  omega

theorem emission_work (conn : Connected G.edge (AllV V)) (cat : Catalog G k rs)
    (pick : ChoiceRel V) :
    sortCost (G.vertices.length + 1) (digits G k) (survivingRows G k pick rs) ≤
      4 * (G.vertices.length * k) := by
  have count := survivor_bound conn cat pick
  have pos := List.length_pos_of_mem (G.covers (Classical.choice (inferInstance : Nonempty V)))
  have b := sort_bound (digits_fit (G := G) (k := k) (rs := survivingRows G k pick rs))
  have len : (digits G k).length = k := by simp [digits]
  rw [len] at b
  apply Nat.le_trans b
  rw [← Nat.mul_assoc,Nat.mul_comm (4 * G.vertices.length) k]
  apply Nat.mul_le_mul_left
  omega

theorem ledger_bound (conn : Connected G.edge (AllV V)) (pol : Policy G k pick)
    (L : ∀ d, Layer G k start d edges) (hk : 1 ≤ k) :
    ledger pick edges L ≤ 4 * (k * edges.length) + 25 * (k * k * G.vertices.length) := by
  have cat := log_catalog L
  have a := compression_work conn L hk
  have b := emission_work conn cat pick
  have c := atom_entries conn cat pick
  have d := separator_entries conn pol cat
  have e := batch_bound cat
  have f := Nat.le_trans (ref_bound (compressed_sizes cat))
    (Nat.mul_le_mul_right k (compressed_cap cat))
  have v := volume_bound conn edges L
  let n := G.vertices.length
  have vol : volume edges L ≤ 2 * (k * edges.length) + 4 * (n * k * k) := by
    have h := Nat.mul_le_mul_right (edges.length + 2*k*n)
      (show k+1 ≤ 2*k by omega)
    apply Nat.le_trans v
    apply Nat.le_trans h
    rw [Nat.mul_add, Nat.mul_assoc 2 k edges.length]
    have eq : 2*k*(2*k*n) = 4*(n*k*k) := by
      rw [show 4 = 2*2 from rfl]
      ac_rfl
    rw [eq]
    exact Nat.le_refl _
  have kn := Nat.le_mul_of_pos_right n hk
  have mk := Nat.le_mul_of_pos_left edges.length hk
  have kk := Nat.le_mul_of_pos_right (n*k) hk
  have sub := Nat.mul_le_mul_right k (Nat.sub_le n 1)
  have refsLe : 2*(n-1)*k ≤ 2*(n*k) := by rw [Nat.mul_assoc]; omega
  have probesLe := Nat.mul_le_mul_right k refsLe
  rw [Nat.mul_assoc 2 (n*k) k] at probesLe
  rw [show k*k*G.vertices.length = n*k*k by unfold n; ac_rfl]
  unfold n at *
  simp only [ledger]
  omega

-- The same L witnesses search coverage, exact duplicate-free output
-- and the event bound. No oracle for regions or targets is an input.
theorem end_to_end (conn : Connected G.edge (AllV V)) (pol : Policy G k pick)
    (L : ∀ d, Layer G k start d edges) (hk : 1 ≤ k) :
    (∀ S, S ∈ separatorRows G k pick (logRows L) ↔ Target G k S) ∧
    (separatorRows G k pick (logRows L)).Nodup ∧
    (∀ A, A ∈ atomRows G k pick (logRows L) ↔ Atom G k A) ∧
    (atomRows G k pick (logRows L)).Nodup ∧
    ledger pick edges L ≤ 4 * (k * edges.length) + 25 * (k * k * G.vertices.length) := by
  obtain ⟨s,t,a,b⟩ := search_to_lists conn pol L
  exact ⟨s,t,a,b,ledger_bound conn pol L hk⟩

end CliqueCoverage

#print axioms CliqueCoverage.RowSort.unique_spec
#print axioms CliqueCoverage.generated_count
#print axioms CliqueCoverage.compressed_cap
#print axioms CliqueCoverage.record_bound
#print axioms CliqueCoverage.batch_bound
#print axioms CliqueCoverage.atom_entries
#print axioms CliqueCoverage.separator_entries
#print axioms CliqueCoverage.end_to_end
