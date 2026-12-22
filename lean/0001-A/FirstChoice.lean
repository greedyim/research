import Owners

set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
variable [Nonempty V] {start : V} {edges : List (V × V)}

-- A concrete first-hit table for all parents. One left-to-right scan.
variable {ι : Type} [DecidableEq ι]

theorem remember_stable {dest : ι → ι} {eligible : ι → Bool}
    {w : ι → Option ι} {p c : ι} (h : w p = some c) (xs : List ι) :
    xs.foldl (remember dest eligible) w p = some c := by
  induction xs generalizing w with
  | nil => exact h
  | cons a l ih =>
    apply ih (w := remember dest eligible w a)
    by_cases eq : p = dest a
    · subst p
      simp [remember,h]
    · unfold remember; split <;> simp [eq,h]

theorem remember_spec (dest : ι → ι) (eligible : ι → Bool) (xs : List ι)
    (p : ι) (w : ι → Option ι) (empty : w p = none) :
    xs.foldl (remember dest eligible) w p =
      xs.find? (fun c => decide (dest c = p) && eligible c) := by
  induction xs generalizing w with
  | nil => exact empty
  | cons a l ih =>
    rw [List.foldl_cons,List.find?_cons]
    by_cases eq : dest a = p
    · subst p
      cases e : eligible a
      · simpa [remember,e] using ih w empty
      · have h : remember dest eligible w a (dest a) = some a := by simp [remember,e,empty]
        simpa [e] using remember_stable (dest := dest) (eligible := eligible) h l
    · have h : remember dest eligible w a p = none := by unfold remember; split <;> simp [Ne.symm eq,empty]
      simpa [eq] using ih _ h

theorem table_spec (L : Levels G k start edges) (P : PredV V) :
    table L P = (children L).find? (fun C => decide (parent L C = P) && test L C) :=
  remember_spec _ _ _ _ _ rfl

theorem eligible_iff (conn : Connected G.edge (AllV V)) (L : Levels G k start edges) :
    Eligible G k P C ↔ C ∈ children L ∧ parent L C = P ∧ test L C = true := by
  constructor
  · intro e
    have l := e.1
    have ne : C ≠ AllV V := fun h => l.lt.2 (by rw [h]; exact fun _ _ => trivial)
    have eq := parent_exact conn L l
    refine ⟨mem_cut.mpr ⟨(nodes_iff L C).mpr l.low,ne⟩,eq,?_⟩
    rw [test,eq,bag_exact conn L ((nodes_iff L P).mpr l.high),decide_eq_true_eq]
    exact (eligibility_by_size l).mp e
  · rintro ⟨m,rfl,h⟩
    obtain ⟨cm,ne⟩ := mem_cut.mp m
    obtain ⟨D,l⟩ := link_exists L cm ne
    rw [test,parent_exact conn L l,bag_exact conn L ((nodes_iff L D).mpr l.high),
      decide_eq_true_eq] at h
    rw [parent_exact conn L l]
    exact (eligibility_by_size l).mpr h

theorem first_policy (conn : Connected G.edge (AllV V)) (L : Levels G k start edges) :
    Policy G k (chosen L) := by
  constructor
  · intro D T h
    rw [chosen,table_spec] at h
    have ok := List.find?_some h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact (eligible_iff conn L).mpr ⟨List.mem_of_find?_eq_some h,ok⟩
  · intro D T U h g
    exact Option.some.inj (Eq.trans (Eq.symm h) g)
  · intro D T eligible
    obtain ⟨m,eq,yes⟩ := (eligible_iff conn L).mp eligible
    cases e : table L D with
    | some C => exact ⟨C,e⟩
    | none =>
      rw [table_spec] at e
      have bad := List.find?_eq_none.mp e T m
      simp [eq,yes] at bad

-- Boundaries not dropped by the first-hit test are sent to the
-- existing digit-based deduplication routine.
theorem savedBags_eq (conn : Connected G.edge (AllV V)) (L : Levels G k start edges) :
    savedBags L = atomRows G k (chosen L) (logRows L) := by
  have eq : (fun P => table L P = none) = (fun P => ∀ C, ¬ chosen L P C) := by
    funext P
    apply propext
    unfold chosen
    cases table L P with
    | none => simp
    | some c => simp
  unfold savedBags atomRows
  rw [eq]
  exact List.map_congr_left (fun P m => bag_exact conn L (mem_cut.mp m).1)

omit [Nonempty V] in
theorem nested_cut {α : Type} (xs : List α) (f g : α → Prop) :
    cutList f (cutList g xs) = cutList (fun a => g a ∧ f a) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold cutList at *
    by_cases hx : g x <;> by_cases h : f x <;> simp [hx,h,ih]

theorem savedCuts_eq (conn : Connected G.edge (AllV V)) (L : Levels G k start edges) :
    savedCuts L = survivingRows G k (chosen L) (logRows L) := by
  unfold savedCuts children survivingRows
  rw [nested_cut]
  have eq : cutList (fun C => C ≠ AllV V ∧ table L (parent L C) ≠ some C) (nodes L) =
      cutList (fun C => ∃ P, Link G k C P ∧ ¬ chosen L P C) (nodes L) := by
    have aux : ∀ xs : List (PredV V), (∀ C, C ∈ xs → C ∈ nodes L) →
        cutList (fun C => C ≠ AllV V ∧ table L (parent L C) ≠ some C) xs =
        cutList (fun C => ∃ P, Link G k C P ∧ ¬ chosen L P C) xs := by
      intro xs sub
      induction xs with
      | nil => rfl
      | cons T l ih =>
        have iff : (T ≠ AllV V ∧ table L (parent L T) ≠ some T) ↔
            (∃ P, Link G k T P ∧ ¬ chosen L P T) := by
          constructor
          · rintro ⟨diff,no⟩
            obtain ⟨D,link⟩ := link_exists L (sub T List.mem_cons_self) diff
            rw [parent_exact conn L link] at no
            exact ⟨D,link,no⟩
          · rintro ⟨D,link,no⟩
            rw [parent_exact conn L link]
            exact ⟨fun h => link.lt.2 (by rw [h]; exact fun _ _ => trivial),no⟩
        have rest := ih (fun a m => sub a (List.mem_cons_of_mem _ m))
        unfold cutList at *
        simp only [List.filter_cons,decide_eq_true_eq,iff,rest]
    exact aux _ (fun _ h => h)
  rw [eq]
  rfl

theorem reduction_exact (conn : Connected G.edge (AllV V)) (L : Levels G k start edges) :
    let rows := uniqueCuts G.vertices.length k ((savedCuts L).map (encode G))
    rows.Nodup ∧ (∀ row, row ∈ rows ↔ ∃ S, Target G k S ∧ encode G S = row) ∧
      (∀ row, row ∈ rows → row.Pairwise (· < ·)) ∧
      (savedBags L).Nodup ∧ (∀ A, A ∈ savedBags L ↔ Atom G k A) := by
  rw [savedCuts_eq conn L,savedBags_eq conn L]
  have pol := first_policy conn L
  obtain ⟨nd,mem,lt,_⟩ := numbered_exact conn pol L
  obtain ⟨a,b⟩ := atoms_list conn pol (log_catalog L)
  exact ⟨nd,mem,lt,b,a⟩

end DAG
end CliqueCoverage
