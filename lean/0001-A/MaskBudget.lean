import SearchBound
namespace CliqueCoverage.Engine.Cost
set_option autoImplicit false
variable {N : Nat} {G : Graph (Fin N)} (p : Job G)
  (P : PredV (Fin N)) [DecidablePred P]

theorem replay (xs : List (Fin N)) (m : Flags) :
    (history p P xs m).1 = fill p.codes P xs m := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [history,fill]
    dsimp only
    split <;> exact ih _

theorem unseen (xs : List (Fin N)) (m : Flags) (x : Fin N)
    (h : x ∈ (history p P xs m).2) : x ∈ xs ∧ m[p.codes.ids[x.val]]? = none := by
  induction xs generalizing m with
  | nil => contradiction
  | cons y ys ih =>
    rw [history] at h
    dsimp only at h
    split at h
    · obtain ⟨a,b⟩ := ih m h
      exact ⟨List.mem_cons_of_mem _ a,b⟩
    · rename_i miss
      rcases List.mem_cons.mp h with eq|rest
      · subst x; exact ⟨List.mem_cons_self,by simpa using miss⟩
      · obtain ⟨a,b⟩ := ih _ rest
        refine ⟨List.mem_cons_of_mem _ a,?_⟩
        rw [Std.HashMap.getElem?_insert] at b
        split at b
        · contradiction
        · exact b

theorem distinct (xs : List (Fin N)) (m : Flags) :
    (history p P xs m).2.Pairwise (fun x y => ¬ p.state.same x y) := by
  induction xs generalizing m with
  | nil => exact .nil
  | cons x xs ih =>
    rw [history]
    dsimp only
    split
    · exact ih _
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ih _⟩
      intro y hit same
      have h := (unseen p P xs _ y hit).2
      rw [Std.HashMap.getElem?_insert,ite_eq_left (beq_iff_eq.mpr ((p.codes.spec x y).mp same))] at h
      contradiction

theorem evaluation_bound :
    (history p P (members p) ∅).2.length ≤ arity p := by
  let b := (pack p).view
  let pay := fun (x : Fin N) (i : Fin (pack p).q) => p.state.R x ∧ b.id x = i
  have fund (x : Fin N) (m : x ∈ (history p P (members p) ∅).2) :
      ∃ i ∈ List.finRange (pack p).q, pay x i := by
    have a := (unseen p P _ _ x m).1
    have h := (List.mem_filter.mp a).2
    letI := p.active
    exact ⟨_,List.mem_finRange _,of_decide_eq_true (show @decide _ (p.active x) = true from h),rfl⟩
  have le := packing _ pay (distinct p P (members p) ∅) fund
    (fun x y _ ne a b' => ne ((b.same _ _ a.1 b'.1).mpr (a.2.trans b'.2.symm)))
  simpa only [arity,List.length_finRange] using le

theorem misses_bound : misses p ≤ arity p := by
  letI := p.bad
  exact evaluation_bound p p.state.bad

variable [DecidableRel G.edge] (law : LevelLaw N) (k : Nat)
  (conn : Connected G.edge (fun _ => True)) (s : Fin N)

theorem charges (xs : List (Job G)) (cap : ∀ j ∈ xs, localSize j ≤ inputSize G) :
    sumOn xs rowCharge ≤ (3 * xs.length + sumOn xs arity) * inputSize G ∧
    sumOn xs (contactCharge law k) ≤ sumOn xs extra * inputSize G := by
  induction xs with
  | nil => simp [sumOn]
  | cons j xs ih =>
    letI : Nonempty (Fin N) := ⟨j.seed⟩
    have one := cap j List.mem_cons_self
    have a := Nat.mul_le_mul (Nat.add_le_add_left (misses_bound j) 3) one
    have b := Nat.mul_le_mul (children_le law k j) one
    obtain ⟨c,d⟩ := ih (fun y m => cap y (List.mem_cons_of_mem j m))
    unfold sumOn at c d ⊢
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,List.sum_cons,
      List.sum_cons,List.sum_cons,List.sum_cons,List.length_cons]
    change rowCharge j + _ ≤ _ ∧ contactCharge law k j + _ ≤ _
    rw [show 3*(xs.length+1)+(arity j+(xs.map arity).sum) =
      3+arity j+(3*xs.length+(xs.map arity).sum) by omega, Nat.add_mul,Nat.add_mul (extra j)]
    exact ⟨Nat.add_le_add a c,Nat.add_le_add b d⟩

theorem layer_charges (n : Nat) :
    let js := jobs law k conn s n
    sumOn js rowCharge ≤ 5*N*inputSize G ∧
    sumOn js (contactCharge law k) ≤ (N-1)*inputSize G := by
  obtain ⟨h,b⟩ := charges law k (jobs law k conn s n) (by
    intro j m
    obtain ⟨r,t⟩ := layer_ready law k conn s n m
    have le := local_le r
    rw [t] at le
    exact le)
  obtain ⟨a,e,_⟩ := layer_jobs law k conn s n
  rw [arity_sum] at h
  exact ⟨Nat.le_trans h (Nat.mul_le_mul_right _ (by omega)),
    Nat.le_trans b (Nat.mul_le_mul_right _ e)⟩
end CliqueCoverage.Engine.Cost
