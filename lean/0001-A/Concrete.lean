import Ledger

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}

open CliqueCoverage.RowSort

-- Executable last stage. The rows must already be canonical. Padding
-- is zero and vertex zero is encoded as one during the radix passes.
theorem pad_inj {a b : Option Nat} (h : pad a = pad b) : a = b := by
  cases a <;> cases b <;> simp [pad] at *
  exact h

theorem uniqueCuts_spec {n : Nat} {xs : List (List Nat)}
    (bound : ∀ row, row ∈ xs → row.length ≤ k ∧ ∀ x, x ∈ row → x < n) :
    (∀ row, row ∈ uniqueCuts n k xs ↔ row ∈ xs) ∧ (uniqueCuts n k xs).Nodup ∧
    (uniqueCuts n k xs).length ≤ xs.length := by
  apply unique_spec
  · intro row m f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    change pad row[i]? < n + 1
    cases h : row[i]? with
    | none => exact Nat.succ_pos _
    | some x => exact Nat.succ_lt_succ ((bound row m).2 x (List.mem_of_getElem? h))
  · intro a ma b mb eq
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k
    · have same : pad a[i]? = pad b[i]? :=
        eq _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
      exact pad_inj same
    · have ki := Nat.le_of_not_lt hi
      rw [List.getElem?_eq_none (Nat.le_trans (bound a ma).1 ki),
          List.getElem?_eq_none (Nat.le_trans (bound b mb).1 ki)]

theorem ranks_ordered (l : List V) (nd : l.Nodup) :
    (l.map (rank l)).Pairwise (· < ·) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have shift : ∀ x, x ∈ l → rank (a::l) x = rank l x + 1 := by
      intro x m
      have ne : a ≠ x := fun e => fresh (e.symm ▸ m)
      simp [rank,List.findIdx_cons,ne]
    have zero : rank (a::l) a = 0 := by simp [rank,List.findIdx_cons]
    rw [List.map_cons,zero,List.pairwise_cons,List.pairwise_map]
    constructor
    · intro x m
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      rw [shift y my]
      exact Nat.succ_pos _
    · apply (List.pairwise_map.mp (ih nd)).imp_of_mem
      intro x y mx my lt
      rw [shift x mx,shift y my]
      exact Nat.succ_lt_succ lt

theorem encode_ordered (G : Graph V) (S : PredV V) :
    (encode G S).Pairwise (· < ·) :=
  List.pairwise_map.mpr ((List.pairwise_map.mp (ranks_ordered G.vertices G.nodup)).filter _)

theorem encoded_member (G : Graph V) (S : PredV V) (x : V) :
    rank G.vertices x ∈ encode G S ↔ S x := by
  rw [encode,List.mem_map]
  constructor
  · rintro ⟨y,m,eq⟩
    have e := symbol_spec G y
    change firstID G (fun z => z = y) = firstID G (fun z => z = x) at eq
    rw [eq,symbol_spec] at e
    cases e
    exact (mem_cut.mp m).2
  · exact fun h => ⟨x,mem_cut.mpr ⟨G.covers x,h⟩,rfl⟩

theorem encode_injective (eq : encode G S = encode G R) : S = R := by
  funext x
  apply propext
  rw [← encoded_member G S x,← encoded_member G R x,eq]

variable [Nonempty V] {start : V} {edges : List (V × V)} {pick : ChoiceRel V}

theorem numbered_exact (conn : Connected G.edge (AllV V)) (pol : Policy G k pick)
    (L : ∀ d, Layer G k start d edges) :
    let out := numberedCuts G k pick (logRows L)
    out.Nodup ∧ (∀ row, row ∈ out ↔ ∃ S, Target G k S ∧ encode G S = row) ∧
    (∀ row, row ∈ out → row.Pairwise (· < ·)) ∧ out.length ≤ G.vertices.length - 1 := by
  let xs := (survivingRows G k pick (logRows L)).map (encode G)
  have cat := log_catalog L
  have spec := survivors_spec conn pol cat
  have ok : ∀ row, row ∈ xs → row.length ≤ k ∧ ∀ x, x ∈ row → x < G.vertices.length := by
    intro row m
    obtain ⟨T,mt,rfl⟩ := List.mem_map.mp m
    constructor
    · rw [encode,List.length_map,cutList,← List.countP_eq_length_filter]
      exact ((spec T).mp mt).1.2
    · intro x mx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp mx
      exact (List.getElem?_eq_some_iff.mp (symbol_spec G y)).choose
  obtain ⟨mem,nd,len⟩ := uniqueCuts_spec ok
  refine ⟨nd,?_,?_,?_⟩
  · intro row
    apply (mem row).trans
    simp only [xs,List.mem_map,spec]
  · intro row m
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp ((mem row).mp m)
    exact encode_ordered G T
  · apply Nat.le_trans len
    rw [show xs.length = (survivingRows G k pick (logRows L)).length from List.length_map _]
    exact survivor_bound conn cat pick

-- Nonadjacent repetitions, a proper prefix, vertex 0, and empty inputs.
#guard uniqueCuts 5 3 [[1,3],[0,2,4],[1],[1,3],[0],[0,2,4],[1]] ==
    [[0],[0,2,4],[1],[1,3]]
#guard uniqueCuts 2 1 [[0],[1],[0]] == [[0],[1]]
#guard uniqueCuts 0 0 [] == []
#guard uniqueCuts 1 0 [[],[]] == [[]]

end CliqueCoverage

#print axioms CliqueCoverage.uniqueCuts_spec
#print axioms CliqueCoverage.encode_injective
#print axioms CliqueCoverage.numbered_exact
