import Propagation

set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
variable [Nonempty V] {start : V} {edges : List (V × V)}

open CliqueCoverage.RowSort

-- Equal regions may be interned. A single bucket pass by decreasing
-- source cardinality supplies a valid schedule even in this representation.
theorem keys_fit (L : Levels G k start edges) :
    Fits (G.vertices.length+1) [priority G] (arcs L) := by
  intro e _ f m
  have eq := List.mem_singleton.mp m
  subst f
  exact Nat.lt_succ_of_le (Nat.sub_le _ _)

theorem schedule_spec (L : Levels G k start edges) :
    Topological (schedule L) ∧ (schedule L).length = (arcs L).length ∧
      (∀ e, e ∈ schedule L ↔ e ∈ arcs L) := by
  obtain ⟨mem,len,ord⟩ := radix_spec (keys_fit L)
  refine ⟨?_,len,mem⟩
  apply ord.imp_of_mem
  intro e f _ mf order eq
  have lt := (arcs_strict L ((mem f).mp mf)).lt G
  have le := size_bound G f.1
  have a : priority G e ≤ priority G f := order.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
  unfold priority at a
  rw [eq] at a
  omega

theorem scheduled_reach (L : Levels G k start edges) (p : Reaches (arcs L) A B) :
    Reaches (schedule L) A B := by
  induction p with
  | refl => exact .refl
  | arc m => exact .arc (((schedule_spec L).2.2 _).mpr m)
  | trans _ _ ih h => exact ih.trans h

theorem nodes_iff (L : Levels G k start edges) (A : PredV V) :
    A ∈ nodes L ↔ Node G k A := (tree_spec (log_catalog L)).1 A

theorem owner_exact (conn : Connected G.edge (AllV V)) (L : Levels G k start edges) (x : V) :
    Node G k (owner L x) ∧ Own G k (owner L x) x := by
  apply owner_sweep (repr := id) (w := seed L) (schedule_spec L).1 _ _ rfl
  · intro T nt tx
    refine ⟨T,ite_eq_left ((nodes_iff L T).mpr nt),?_⟩
    obtain ⟨_,_,g,rfl,_⟩ := nt
    exact scheduled_reach L (to_leaf conn L g tx)
  · intro T
    unfold seed
    split
    · rename_i m
      exact ⟨(nodes_iff L T).mp m,subset_self⟩
    · exact ⟨root_node G k,fun _ _ => trivial⟩
  · intro e m
    exact (arcs_strict L (((schedule_spec L).2.2 e).mp m)).1

-- Build a bag by adding each vertex to its owner's boundary.
theorem bag_exact (conn : Connected G.edge (AllV V)) (L : Levels G k start edges)
    (m : R ∈ nodes L) : builtBag L R = Bag G k R := by
  funext z
  obtain ⟨no,oz⟩ := owner_exact conn L z
  apply propext
  have eq : owner L z = R ↔ Own G k R z :=
    ⟨fun e => e ▸ oz,fun h => owner_unique no ((nodes_iff L _).mp m) oz h⟩
  exact or_congr eq Iff.rfl

-- The minimum-weight owner among the boundary vertices is the parent.
theorem scan_spec (L : Levels G k start edges) (z : PredV V) (xs : List V) :
    (scan L z xs = z ∨ ∃ x, x ∈ xs ∧ scan L z xs = owner L x) ∧
    size G (scan L z xs) ≤ size G z ∧
    ∀ x, x ∈ xs → size G (scan L z xs) ≤ size G (owner L x) := by
  induction xs generalizing z with
  | nil => exact ⟨.inl rfl,Nat.le_refl _,by simp⟩
  | cons a l ih =>
    let w := better (size G) z (owner L a)
    have choice : w = z ∨ w = owner L a := by unfold w better; split <;> simp
    have le : size G w ≤ size G z ∧ size G w ≤ size G (owner L a) := by
      unfold w better
      split <;> omega
    obtain ⟨src,best,rest⟩ := ih w
    refine ⟨?_,Nat.le_trans best le.1,?_⟩
    · rcases src with eq | ⟨x,m,e⟩
      · rcases choice with h | h
        · exact .inl (eq.trans h)
        · exact .inr ⟨a,List.mem_cons_self,eq.trans h⟩
      · exact .inr ⟨x,List.mem_cons_of_mem _ m,e⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl | h
      · exact Nat.le_trans best le.2
      · exact rest _ h

theorem parent_exact (conn : Connected G.edge (AllV V)) (L : Levels G k start edges)
    (l : Link G k C P) : parent L C = P := by
  obtain ⟨⟨z,bz,oz⟩,above⟩ := parent_index conn l
  obtain ⟨o,h⟩ := owner_exact conn L z
  have eq := owner_unique o l.high h oz
  obtain ⟨src,_,best⟩ := scan_spec L (AllV V) (cutList (Boundary G C) G.vertices)
  have le : size G (parent L C) ≤ size G P := by
    rw [← eq]
    exact best z (mem_cut.mpr ⟨G.covers z,bz⟩)
  have sub : Sub P (parent L C) := by
    unfold parent
    rcases src with e | ⟨x,m,e⟩
    · rw [e]; exact fun _ _ => trivial
    · rw [e]
      exact above x _ (mem_cut.mp m).2 (owner_exact conn L x).1 (owner_exact conn L x).2
  exact (sub.eq (Classical.byContradiction fun no =>
    Nat.not_le_of_lt (Proper.lt ⟨sub,no⟩ G) le)).symm

theorem link_exists (L : Levels G k start edges) (m : C ∈ nodes L) (diff : C ≠ AllV V) :
    ∃ P, Link G k C P := by
  have le : Sub C (AllV V) := fun _ _ => trivial
  obtain ⟨P,l,_⟩ := parent_of ((nodes_iff L C).mp m)
    ⟨le,fun h => diff (le.eq h)⟩ (root_node G k)
  exact ⟨P,l⟩

end DAG
end CliqueCoverage
