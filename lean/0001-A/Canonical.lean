import Specification
namespace Paper

theorem insert_spec (a : Nat) (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    (insertID a xs).1.Perm (a :: xs) ∧ (insertID a xs).1.Pairwise (· ≤ ·) ∧
    (insertID a xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [insertID]
  | cons b bs ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp h
    rw [insertID]
    split
    · rename_i ab
      refine ⟨.refl _,List.pairwise_cons.mpr ⟨?_,h⟩,Nat.succ_le_succ (Nat.zero_le _)⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|m
      · exact ab
      · exact Nat.le_trans ab (front c m)
    · rename_i ab
      obtain ⟨p,s,cost⟩ := ih tail
      refine ⟨(p.cons b).trans (.swap a b bs),List.pairwise_cons.mpr ⟨?_,s⟩,
        Nat.succ_le_succ cost⟩
      intro c hc
      rcases List.mem_cons.mp (p.mem_iff.mp hc) with rfl|m
      · omega
      · exact front c m

theorem order_spec (xs : List Nat) :
    (orderIDs xs).1.Perm xs ∧ (orderIDs xs).1.Pairwise (· ≤ ·) ∧
    2 * (orderIDs xs).2 + xs.length ≤ xs.length * xs.length := by
  induction xs with
  | nil => simp [orderIDs]
  | cons a xs ih =>
    obtain ⟨p,s,cost⟩ := ih
    obtain ⟨q,t,d⟩ := insert_spec a _ s
    rw [p.length_eq] at d
    rw [orderIDs]
    refine ⟨q.trans (p.cons a),t,?_⟩
    simp only [List.length_cons,Nat.succ_mul,Nat.mul_succ]
    omega

theorem batch (k : Nat) (xs ys : List (List Nat)) (perm : Reordered xs ys)
    (ok : ∀ y ∈ ys, y.Pairwise (· < ·) ∧ y.length ≤ k) :
    (xs.map fun x => (orderIDs x).1) = ys ∧
    2 * comparisons xs ≤ k*(k-1)*ys.length := by
  induction perm with
  | nil => simp [comparisons]
  | @cons a b as bs p _ ih =>
    obtain ⟨s,bnd⟩ := ok b (by simp)
    obtain ⟨eq,c⟩ := ih fun y m => ok y (by simp [m])
    obtain ⟨q,t,d⟩ := order_spec a
    have e := (q.trans p).eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) t
      (s.imp (fun l => Nat.le_of_lt l))
    rw [p.length_eq] at d
    have m := Nat.mul_le_mul bnd (Nat.sub_le_sub_right bnd 1)
    rw [Nat.mul_sub,Nat.mul_one] at m
    refine ⟨by simp only [List.map_cons,e,eq],?_⟩
    change 2 * ((orderIDs a).2 + comparisons as) ≤ k*(k-1)*(bs.length+1)
    rw [Nat.mul_succ]
    omega
end Paper
