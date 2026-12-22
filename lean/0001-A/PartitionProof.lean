import Descending
namespace CliqueCoverage.Engine.Desc
set_option autoImplicit false
variable {q : Nat} {s : Parts q} {es : List (Edge q)} {e : Edge q}

def same (s : Parts q) (x y : Fin q) := s.ids[x.val] = s.ids[y.val]
def used (s : Parts q) : PredV (Fin q) := fun v => ∃ x : Fin q, s.ids[x.val] = v
noncomputable def count (s : Parts q) := tally (List.finRange q) (used s)

theorem link_spec (s : Parts q) (e : Edge q) :
    same (link s e) e.1 e.2 ∧
    (∀ x y, same s x y → same (link s e) x y) ∧
    (link s e).checks = s.checks + 1 ∧
    (link s e).merges + count (link s e) ≤ s.merges + count s := by
  unfold link
  dsimp only
  split
  · rename_i eq
    exact ⟨eq,fun _ _ h => h,rfl,Nat.le_refl _⟩
  · rename_i ne
    let u := s.ids[e.1.val]
    let v := s.ids[e.2.val]
    let t : Parts q := ⟨s.ids.map (fun z => if z = u then v else z),s.checks+1,s.merges+1⟩
    have sub : Sub (used t) (used s) := by
      rintro z ⟨x,rfl⟩
      simp only [t,Vector.getElem_map]
      split
      · exact ⟨e.2,rfl⟩
      · exact ⟨x,rfl⟩
    have gone : ¬ used t u := by
      rintro ⟨x,h⟩
      simp only [t,Vector.getElem_map] at h
      split at h
      · exact ne h.symm
      · contradiction
    have lt : count t < count s :=
      tally_strict sub (show used s u from ⟨e.1,rfl⟩) gone _ (List.mem_finRange u)
    refine ⟨?_,?_,rfl,show s.merges+1+count t ≤ s.merges+count s by omega⟩
    · simp [same,Ne.symm ne]
    · intro x y eq
      unfold same at *
      simp only [Vector.getElem_map,eq]

def Sound (R : Fin q → Fin q → Prop) (s : Parts q) :=
  ∀ x y, same s x y → R x y

theorem link_sound {R : Fin q → Fin q → Prop} (equiv : Equivalence R)
    (h : Sound R s) (hit : R e.1 e.2) : Sound R (link s e) := by
  intro x y eq
  simp only [same,link] at eq
  split at eq
  · exact h x y eq
  · simp only [Vector.getElem_map] at eq
    split at eq <;> split at eq
    · rename_i a b
      exact h x y (a.trans b.symm)
    · rename_i a _
      exact equiv.trans (h x e.1 a) (equiv.trans hit (h e.2 y eq))
    · rename_i _ b
      exact equiv.trans (h x e.2 eq) (equiv.trans (equiv.symm hit) (h e.1 y b.symm))
    · exact h x y eq

theorem batch_spec (s : Parts q) (es : List (Edge q)) :
    (∀ e ∈ es, same (batch es s) e.1 e.2) ∧
    (∀ x y, same s x y → same (batch es s) x y) ∧
    (batch es s).checks = s.checks + es.length ∧
    (batch es s).merges + count (batch es s) ≤ s.merges + count s := by
  induction es generalizing s with
  | nil => exact ⟨by simp,fun _ _ h => h,rfl,Nat.le_refl _⟩
  | cons e es ih =>
    obtain ⟨hit,keep,work,le⟩ := link_spec s e
    obtain ⟨more,inc,c,l⟩ := ih (link s e)
    rw [batch]
    refine ⟨?_,fun x y h => inc x y (keep x y h),by rw [c,work,List.length_cons]; omega,
      Nat.le_trans l le⟩
    intro a m
    rcases List.mem_cons.mp m with rfl | m
    · exact inc _ _ hit
    · exact more a m

theorem batch_sound {R : Fin q → Fin q → Prop} (equiv : Equivalence R)
    (h : Sound R s) (edges : ∀ e ∈ es, R e.1 e.2) : Sound R (batch es s) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    exact ih (link_sound equiv h (edges e List.mem_cons_self))
      (fun a m => edges a (List.mem_cons_of_mem e m))

theorem initial_sound {R : Fin q → Fin q → Prop} (eq : Equivalence R) :
    Sound R (fresh q) := by
  intro x y m
  have e : x = y := by simpa [same,fresh] using m
  exact e ▸ eq.refl x

theorem merge_bound (h : s.merges + count s ≤ count (fresh q)) : s.merges ≤ q - 1 := by
  have hi : count (fresh q) ≤ q := by
    simpa only [List.length_finRange] using (show count (fresh q) ≤ (List.finRange q).length from List.countP_le_length)
  cases q with
  | zero => omega
  | succ q =>
    let x : Fin (q+1) := 0
    have pos : 0 < count s := by
      classical
      apply List.countP_pos_iff.mpr
      exact ⟨s.ids[x.val],List.mem_finRange _,decide_eq_true (show used s _ from ⟨x,rfl⟩)⟩
    omega
end CliqueCoverage.Engine.Desc
