import CliqueCoverage
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N : Nat}

-- Reference reachability. Each round reads a snapshot of the previous round.
def flood (E : Fin N → Fin N → Prop) [DecidableRel E] (a : Fin N) :
    Nat → List (Fin N)
  | 0 => [a]
  | n+1 =>
    let old := flood E a n
    (List.finRange N).filter fun y => decide (y ∈ old ∨ ∃ x ∈ old, E x y)

variable {E : Fin N → Fin N → Prop} [DecidableRel E] {a y : Fin N} {n : Nat}

theorem flood_step : y ∈ flood E a (n+1) ↔
    y ∈ flood E a n ∨ ∃ x ∈ flood E a n, E x y := by
  simp [flood]

theorem flood_sound (m : y ∈ flood E a n) : Walk E a y := by
  induction n generalizing y with
  | zero => simp [flood] at m; subst y; exact .start
  | succ _ ih =>
    rcases flood_step.mp m with prev | ⟨x,h,e⟩
    · exact ih prev
    · exact .step (ih h) e

theorem seed_mem (n : Nat) : a ∈ flood E a n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ _ ih => exact flood_step.mpr (.inl ih)

theorem flood_complete (p : Walk E a y) : y ∈ flood E a N := by
  let count := fun n => tally (List.finRange N) (fun x => x ∈ flood E a n)
  have grow (n : Nat) (miss : y ∉ flood E a n) : count n < count (n+1) := by
    have outside : ∃ z, z ∈ flood E a (n+1) ∧ z ∉ flood E a n := by
      apply Classical.byContradiction
      intro no
      apply miss
      clear miss
      induction p with
      | start => exact seed_mem _
      | @step x z _ edge ih =>
        exact Classical.byContradiction fun ne =>
          no ⟨z,flood_step.mpr (.inr ⟨x,ih,edge⟩),ne⟩
    obtain ⟨z,hz,before⟩ := outside
    exact tally_strict (X := fun x => x ∈ flood E a n) (Y := fun x => x ∈ flood E a (n+1)) (a := z) (fun _ m => flood_step.mpr (.inl m)) hz before _ (List.mem_finRange _)
  have lower (n : Nat) (miss : y ∉ flood E a n) : n+1 ≤ count n := by
    induction n with
    | zero =>
      have h : tally (List.finRange N) (fun _ => False) < count 0 :=
        tally_strict (fun _ h => False.elim h) (seed_mem (E := E) (a := a) 0)
          (fun h => h) _ (List.mem_finRange _)
      omega
    | succ n ih =>
      have no : y ∉ flood E a n := fun e => miss (flood_step.mpr (.inl e))
      exact Nat.lt_of_le_of_lt (ih no) (grow n no)
  apply Classical.byContradiction
  intro miss
  have le : count N ≤ (List.finRange N).length := List.countP_le_length
  rw [List.length_finRange] at le
  exact (Nat.not_le_of_lt (lower N miss)) le

def walkDec (E : Fin N → Fin N → Prop) [DecidableRel E] (x y : Fin N) :
    Decidable (Walk E x y) :=
  decidable_of_iff (y ∈ flood E x N) ⟨flood_sound,flood_complete⟩

structure Cached (α : Type) where
  read : α

@[noinline] def cache (P : Fin N → Prop) [DecidablePred P] : Cached (DecidablePred P) :=
  let vals := Vector.ofFn fun x => decide (P x)
  ⟨fun x => decidable_of_iff (vals[x.val] = true) (by simp [vals])⟩

@[noinline] def cacheRel (P : Fin N → Fin N → Prop) [DecidableRel P] : Cached (DecidableRel P) :=
  let vals := Vector.ofFn fun x => Vector.ofFn fun y => decide (P x y)
  ⟨fun x y => decidable_of_iff (vals[x.val][y.val] = true) (by simp [vals])⟩

end CliqueCoverage.Engine
