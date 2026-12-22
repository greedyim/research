import ForestProof
import SweepProof
namespace CliqueCoverage.Engine.Stamp
open Desc
set_option autoImplicit false
variable {q h i : Nat} {s : Stats q} {t : Parts q} {f : Forest q} {u v : Fin q}

def glued (u v x y : Fin q) := x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

theorem rewrite_iff (u v x y : Fin q) :
    (if x = u then v else x) = (if y = u then v else y) ↔ glued u v x y := by
  unfold glued; grind

theorem link_iff (t : Parts q) (e : Edge q) (x y : Fin q) :
    same (link t e) x y ↔ same t x y ∨ (same t x e.1 ∧ same t y e.2) ∨
      (same t x e.2 ∧ same t y e.1) := by
  unfold same link
  dsimp only
  split
  · grind
  · simp only [Vector.getElem_map,rewrite_iff,glued]

theorem combined (g : Good f i) (a : IsRoot f u) (b : IsRoot f v) (ne : u ≠ v) :
    let r := combine f i u v
    Good r i ∧ (∀ j, i < j → ∀ x, root r j x = root f j x) ∧
      ∀ x y, root r 0 x = root r 0 y ↔ glued u v (root f 0 x) (root f 0 y) := by
  unfold combine
  split
  · rename_i le
    refine ⟨healthy g a b ne le,fun _ h => frozen g a b ne h,?_⟩
    intro x y
    rw [redirect g a b ne le,redirect g a b ne le,rewrite_iff]
  · rename_i no
    have le := Nat.le_of_not_ge no
    refine ⟨healthy g b a ne.symm le,fun _ h => frozen g b a ne.symm h,?_⟩
    intro x y
    rw [redirect g b a ne.symm le,redirect g b a ne.symm le,rewrite_iff]
    unfold glued; grind

-- No representative names are prescribed. Only equality of names matters.
structure Matches (i : Nat) (s : Stats q) (t : Parts q) : Prop where
  ok : Good s.forest i
  equiv : ∀ x y, same t x y ↔ root s.forest 0 x = root s.forest 0 y
  checks : s.checks = t.checks
  merges : s.merges = t.merges
  work : s.probes ≤ s.checks * (2 * steps q)

theorem begin_match (q i : Nat) : Matches i (start q) (fresh q) := by
  refine ⟨initial q i,?_,rfl,rfl,Nat.zero_le _⟩
  intro x y
  have r (z : Fin q) : root (singletonForest q) 0 z = z :=
    root_eq _ _ _ (.inl (by simp [IsRoot]))
  simp [same,start,fresh,r]

theorem insert_match (m : Matches i s t) (e : Edge q) :
    Matches i (insert i s e) (link t e) ∧
    ∀ j, i < j → ∀ x, root (insert i s e).forest j x = root s.forest j x := by
  have cost : s.probes + (lookup s.forest 0 e.1).2 + (lookup s.forest 0 e.2).2 ≤
      (s.checks+1) * (2 * steps q) := by
    rw [Nat.add_mul,Nat.one_mul]
    have := m.work
    have p := (bounded m.ok 0 e.1).2.2
    have r := (bounded m.ok 0 e.2).2.2
    omega
  have h := m.equiv e.1 e.2
  unfold insert
  dsimp only
  split
  · rename_i eq
    have old : t.ids[e.1.val] = t.ids[e.2.val] := h.mpr eq
    simp only [link,ite_eq_left old]
    exact ⟨⟨m.ok,m.equiv,congrArg Nat.succ m.checks,m.merges,cost⟩,fun _ _ _ => trivial⟩
  · rename_i ne
    have old : t.ids[e.1.val] ≠ t.ids[e.2.val] := fun a => ne (h.mp a)
    obtain ⟨ok,fr,eq⟩ := combined m.ok (terminal m.ok e.1) (terminal m.ok e.2) ne
    refine ⟨⟨ok,?_,?_,?_,cost⟩,fr⟩
    · intro x y
      rw [link_iff,m.equiv,m.equiv,m.equiv,m.equiv,m.equiv]
      exact (eq x y).symm
    · simp only [link,ite_eq_right old,m.checks]
    · simp only [link,ite_eq_right old,m.merges]

theorem run_match (m : Matches i s t) (es : List (Edge q)) :
    Matches i (run i es s) (batch es t) ∧
    ∀ j, i < j → ∀ x, root (run i es s).forest j x = root s.forest j x := by
  induction es generalizing s t with
  | nil => exact ⟨m,fun _ _ _ => rfl⟩
  | cons e es ih =>
    obtain ⟨one,fr⟩ := insert_match m e
    obtain ⟨many,fr'⟩ := ih one
    exact ⟨many,fun j lt x => (fr' j lt x).trans (fr j lt x)⟩

theorem color_iff (es : List (Edge q)) (x y : Fin q) :
    (colors es)[x.val] = (colors es)[y.val] ↔ same (batch es (fresh q)) x y := by
  simp only [colors,Vector.getElem_ofFn,Fin.eta]
  exact ((run_match (begin_match q 0) es).1.equiv x y).symm

def Saved (i : Nat) (s : Stats q) (t : Index q h) :=
  ∀ j : Fin h, i ≤ j.val → ∀ x y, together t j x y ↔
    root s.forest j.val x = root s.forest j.val y

theorem down_match (b : Bins q h) (n : Nat) (le : n ≤ h) (s : Stats q) (t : Index q h)
    (m : Matches n s t.last) (past : Saved n s t) :
    Matches 0 (down b n le s) (descend b n le t).last ∧
      Saved 0 (down b n le s) (descend b n le t) := by
  induction n generalizing s t with
  | zero => exact ⟨m,past⟩
  | succ n ih =>
    obtain ⟨ok,fr⟩ := run_match {m with ok := m.ok.lower (Nat.le_succ n)} b[n]
    rw [down,descend]
    apply ih _ _ _ ok
    intro j lt x y
    by_cases hit : n = j.val
    · subst n
      unfold together
      simp only [Vector.getElem_set_self]
      rw [current ok.ok (Nat.le_refl _),current ok.ok (Nat.le_refl _)]
      exact ok.equiv _ _
    · have hi : n < j.val := by omega
      rw [fr _ hi x,fr _ hi y]
      unfold together
      simp only [Vector.getElem_set_ne le j.isLt hit]
      exact past j hi x y

theorem simulation (d : Fin q → Fin h) (es : List (Edge q)) :
    Matches 0 (build d es) (sweep d es).last ∧ Saved 0 (build d es) (sweep d es) := by
  unfold build sweep
  apply down_match _ _ _ _ _ (begin_match q h)
  intro j hj
  exact False.elim (Nat.not_le_of_lt j.isLt hj)

theorem threshold (d : Fin q → Fin h) (es : List (Edge q)) (j : Fin h) (x y : Fin q) :
    together (sweep d es) j x y ↔
      root (build d es).forest j.val x = root (build d es).forest j.val y :=
  (simulation d es).2 j (Nat.zero_le _) x y

theorem budget (d : Fin q → Fin h) (es : List (Edge q)) :
    let s := build d es
    s.checks = es.length ∧ s.merges ≤ q - 1 ∧ s.probes ≤ es.length * (2 * steps q) ∧
      ∀ j x, 0 < (lookup s.forest j x).2 ∧ (lookup s.forest j x).2 ≤ steps q := by
  have m := (simulation d es).1
  obtain ⟨c,w⟩ := sweep_cost d es
  have eq := m.checks.trans c
  exact ⟨eq,m.merges ▸ w,eq ▸ m.work,fun j x => (bounded m.ok j x).2⟩
end CliqueCoverage.Engine.Stamp
