import PartitionProof
namespace CliqueCoverage.Engine.Desc
set_option autoImplicit false
variable {q h : Nat} {b : Bins q h} {es : List (Edge q)} {d : Fin q → Fin h}

theorem mem_arcs (a : Adj q) (x y : Fin q) :
    (x,y) ∈ arcs a ↔ y ∈ a[x.val] := by
  simp [arcs]

theorem length_arcs (a : Adj q) : (arcs a).length = slots a (List.finRange q) := by
  simp [arcs,List.length_flatMap,slots]

theorem key_ge (i : Fin h) (e : Edge q) :
    i.val ≤ (key d e).val ↔ i.val ≤ (d e.1).val ∧ i.val ≤ (d e.2).val := by
  simp [key] <;> omega

theorem scatter_mem (i : Fin h) (e : Edge q) (es : List (Edge q)) (b : Bins q h) :
    e ∈ (scatter d es b)[i.val] ↔ e ∈ b[i.val] ∨ (e ∈ es ∧ key d e = i) := by
  induction es generalizing b with
  | nil => simp [scatter]
  | cons x xs ih =>
    rw [scatter,ih,Vector.getElem_set]
    by_cases eq : key d x = i
    · simp only [eq,ite_true,List.mem_cons]; grind
    · have ne : (key d x).val ≠ i.val := fun z => eq (Fin.ext z)
      simp only [ite_eq_right ne,List.mem_cons]; grind

def mass (b : Bins q h) : (n : Nat) → n ≤ h → Nat
  | 0, _ => 0
  | n+1, p => mass b n (Nat.le_of_succ_le p) + b[n].length

theorem add_slot (b : Bins q h) (i : Fin h) (e : Edge q) (n : Nat) (le : n ≤ h) :
    mass (b.set i.val (e :: b[i.val])) n le =
      mass b n le + (if i.val < n then 1 else 0) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass,mass,ih,Vector.getElem_set]
    by_cases eq : i.val = n
    · subst n; simp [Nat.add_assoc]
    · rw [ite_eq_right eq]; split <;> split <;> omega

theorem scatter_count (es : List (Edge q)) (b : Bins q h) :
    mass (scatter d es b) h (Nat.le_refl _) = mass b h (Nat.le_refl _) + es.length := by
  induction es generalizing b with
  | nil => simp [scatter]
  | cons e es ih =>
    rw [scatter,ih,add_slot,ite_eq_left (key d e).isLt,List.length_cons]
    omega

theorem empty_mass (n : Nat) (le : n ≤ h) :
    mass (Vector.replicate h ([] : List (Edge q))) n le = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mass,ih,Vector.getElem_replicate]; rfl

theorem descend_cost (b : Bins q h) (n : Nat) (le : n ≤ h) (t : Index q h) :
    let z := (descend b n le t).last
    z.checks = t.last.checks + mass b n le ∧
    z.merges + count z ≤ t.last.merges + count t.last := by
  induction n generalizing t with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ n ih =>
    rw [descend]
    obtain ⟨_,_,work,c⟩ := batch_spec t.last b[n]
    obtain ⟨w,cost⟩ := ih (Nat.le_of_succ_le le)
      ⟨batch b[n] t.last,t.atHeight.set n (batch b[n] t.last).ids⟩
    refine ⟨?_,Nat.le_trans cost c⟩
    dsimp only at w ⊢
    rw [w,work,mass]
    omega

theorem sweep_cost (d : Fin q → Fin h) (es : List (Edge q)) :
    let z := (sweep d es).last
    z.checks = es.length ∧ z.merges ≤ q - 1 := by
  unfold sweep
  dsimp only
  obtain ⟨w,c⟩ := descend_cost (scatter d es (Vector.replicate h [])) h (Nat.le_refl _)
    ⟨fresh q,Vector.replicate h (fresh q).ids⟩
  rw [scatter_count,empty_mass] at w
  exact ⟨by simpa [fresh] using w,merge_bound (by simpa [fresh] using c)⟩

theorem frozen (b : Bins q h) (n : Nat) (le : n ≤ h) (t : Index q h)
    (i : Fin h) (done : n ≤ i.val) :
    (descend b n le t).atHeight[i.val] = t.atHeight[i.val] := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [descend]
    dsimp only
    rw [ih _ _ (by omega)]
    exact Vector.getElem_set_ne le i.isLt (by omega)

-- A snapshot generates the least equivalence containing all the edges
-- whose two endpoints are still present at this threshold.
theorem query (i : Fin h) (n : Nat) (le : n ≤ h) (lt : i.val < n)
    (t : Index q h) (R : Fin q → Fin q → Prop) (eq : Equivalence R)
    (old : ∀ j : Fin h, n ≤ j.val → ∀ e ∈ b[j.val], same t.last e.1 e.2)
    (sound : Sound R t.last)
    (ok : ∀ j : Fin h, i.val ≤ j.val → ∀ e ∈ b[j.val], R e.1 e.2) :
    (∀ j : Fin h, i.val ≤ j.val → ∀ e ∈ b[j.val],
      together (descend b n le t) i e.1 e.2) ∧
    (∀ x y, together (descend b n le t) i x y → R x y) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    let s := batch b[n] t.last
    let u : Index q h := ⟨s,t.atHeight.set n s.ids⟩
    have rel : Sound R s := batch_sound eq sound (ok ⟨n,le⟩ (Nat.le_of_lt_succ lt))
    have prev (j : Fin h) (hi : n ≤ j.val) (e) (m : e ∈ b[j.val]) :
        same s e.1 e.2 := by
      obtain ⟨hits,keep,_⟩ := batch_spec t.last b[n]
      by_cases p : n = j.val
      · subst n; exact hits e m
      · exact keep _ _ (old j (by omega) e m)
    rw [descend]
    by_cases p : n = i.val
    · subst n
      have done : (descend b i.val (Nat.le_of_succ_le le) u).atHeight[i.val] = s.ids :=
        (frozen b i.val _ u i (Nat.le_refl _)).trans (Vector.getElem_set_self _)
      have iff (x y) : together (descend b i.val (Nat.le_of_succ_le le) u) i x y ↔
          same s x y := by unfold together; rw [done]; rfl
      exact ⟨fun j hj e m => (iff _ _).mpr (prev j hj e m),
        fun x y a => rel _ _ ((iff x y).mp a)⟩
    · exact ih (Nat.le_of_succ_le le) (by omega) u prev rel ok

theorem universal (d : Fin q → Fin h) (es : List (Edge q)) (i : Fin h)
    (R : Fin q → Fin q → Prop) (eq : Equivalence R)
    (ok : ∀ e ∈ es, i.val ≤ (d e.1).val → i.val ≤ (d e.2).val → R e.1 e.2) :
    (∀ e ∈ es, i.val ≤ (d e.1).val → i.val ≤ (d e.2).val →
      together (sweep d es) i e.1 e.2) ∧
    (∀ x y, together (sweep d es) i x y → R x y) := by
  let b := scatter d es (Vector.replicate h [])
  have mem (j : Fin h) (e : Edge q) : e ∈ b[j.val] ↔ e ∈ es ∧ key d e = j := by
    simp [b,scatter_mem]
  have good (j : Fin h) (hj : i.val ≤ j.val) (e) (m : e ∈ b[j.val]) : R e.1 e.2 := by
    obtain ⟨hit,rfl⟩ := (mem j e).mp m
    exact (key_ge i e).mp hj |>.elim (ok e hit)
  obtain ⟨c,s⟩ := query (b := b) i h (Nat.le_refl _) i.isLt
    ⟨fresh q,Vector.replicate h (fresh q).ids⟩ R eq
    (fun j hn => False.elim (Nat.not_le_of_lt j.isLt hn)) (initial_sound eq) good
  exact ⟨fun e m x y => c (key d e) ((key_ge i e).mpr ⟨x,y⟩) e
    ((mem _ e).mpr ⟨m,rfl⟩),s⟩
end CliqueCoverage.Engine.Desc
