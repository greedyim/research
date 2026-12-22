import UnionDAG

set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}

variable {ι β : Type} [DecidableEq ι] {es : List (ι × ι)} {s u : ι}

-- Each update reads its source after all updates to that source.
theorem no_incoming (f : β → Nat) (w : ι → β)
    (free : ∀ e, e ∈ es → s ≠ e.2) : sweep f w es s = w s := by
  induction es generalizing w with
  | nil => rfl
  | cons e l ih =>
    change sweep f (relax f w e) l s = _
    rw [ih _ (fun b m => free b (List.mem_cons_of_mem e m))]
    exact ite_eq_right (free e List.mem_cons_self)

theorem decreases (f : β → Nat) (w : ι → β) (es : List (ι × ι)) (j : ι) :
    f (sweep f w es j) ≤ f (w j) := by
  induction es generalizing w with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    apply Nat.le_trans (ih (relax f w e))
    unfold relax better
    split <;> first | exact Nat.le_refl _ | split <;> omega

theorem edge_min (f : β → Nat) (w : ι → β) (order : Topological es)
    (m : (s,u) ∈ es) : f (sweep f w es u) ≤ f (sweep f w es s) := by
  induction es generalizing w with
  | nil => cases m
  | cons e l ih =>
    obtain ⟨free,sorted⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp m with eq | tail
    · subst e
      change f (sweep f (relax f w (s,u)) l u) ≤ f (sweep f (relax f w (s,u)) l s)
      rw [no_incoming f _ free]
      apply Nat.le_trans (decreases _ _ _ _)
      by_cases h : s = u
      · subst s
        exact Nat.le_refl _
      change f (if u = u then better f (w u) (w s) else w u) ≤ f (if s = u then better f (w s) (w s) else w s)
      rw [ite_eq_left rfl,ite_eq_right h,better]
      split <;> omega
    · exact ih (relax f w e) sorted tail

theorem path_min (f : β → Nat) (w : ι → β) (order : Topological es)
    (path : Reaches es s u) : f (sweep f w es u) ≤ f (w s) := by
  apply Nat.le_trans _ (decreases f w es s)
  induction path with
  | refl => exact Nat.le_refl _
  | arc m => exact edge_min f w order m
  | trans _ _ ih jh => exact Nat.le_trans jh ih

-- This invariant allows separate integer IDs for equal vertex sets.
theorem sweep_sound {repr : ι → PredV V} {w : ι → PredV V}
    (safe : Sound G k repr w) (sub : ∀ e, e ∈ es → Sub (repr e.2) (repr e.1)) :
    Sound G k repr (sweep (size G) w es) := by
  induction es generalizing w with
  | nil => exact safe
  | cons e l ih =>
    apply ih (w := relax (size G) w e) _ (fun b m => sub b (List.mem_cons_of_mem _ m))
    intro j
    unfold relax
    by_cases eq : j = e.2
    · rw [ite_eq_left eq,better]
      split
      · exact ⟨(safe e.1).1,eq.symm ▸ (sub e List.mem_cons_self).chain (safe e.1).2⟩
      · exact safe j
    · rw [ite_eq_right eq]
      exact safe j

-- Only one seed per selected region is required. A default seed for
-- the entire vertex set is harmless, even at nodes with no incoming arcs.
theorem owner_sweep {repr : ι → PredV V} {w : ι → PredV V} (order : Topological es)
    (safe : Sound G k repr w) (sub : ∀ e, e ∈ es → Sub (repr e.2) (repr e.1))
    (atLeaf : repr u x)
    (covers : ∀ T, Node G k T → T x → ∃ j, w j = T ∧ Reaches es j u) :
    Node G k (sweep (size G) w es u) ∧ Own G k (sweep (size G) w es u) x := by
  obtain ⟨node,le⟩ := sweep_sound safe sub u
  refine ⟨node,le x atLeaf,?_⟩
  intro T nt lt tx
  obtain ⟨j,eq,p⟩ := covers T nt tx
  have b := path_min (size G) w order p
  rw [eq] at b
  exact Nat.not_le_of_lt (lt.lt G) b

-- An executable version for array indices, with owner ID 0 as default.
-- A numerical propagation test with shared vertex 0 and two paths to it.
-- Weights select the smaller containing region independently of ID order.
#guard pushIDs [4,2,3] [0,0,0,1,2,0] [(5,3),(5,2),(4,0),(4,1),(4,2),(3,0),(3,1)]
  [0,1,2] == [1,1,2]

end DAG
end CliqueCoverage
