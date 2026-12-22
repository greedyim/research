import Model

set_option autoImplicit false
namespace CliqueCoverage.RowSort

variable {α : Type} {n : Nat} {xs : List α} {keys : List (α → Nat)}

-- Stable buckets. A table is modelled extensionally by its values at each index.
theorem bucket (f : α → Nat) (xs : List α) (j : Nat) :
    fill f xs j = xs.filter (fun a => decide (f a = j)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases eq : j = f a
    · subst j
      simp [fill,ih]
    · simp [fill,eq,Ne.symm eq,ih]

theorem mem_pass (f : α → Nat) (x : α) :
    x ∈ pass n f xs ↔ x ∈ xs ∧ f x < n := by
  unfold pass
  simp only [List.mem_flatMap,List.mem_range,bucket,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨_,lt,mem,e⟩ => ⟨mem,e.symm ▸ lt⟩, fun ⟨m,lt⟩ => ⟨_,lt,m,rfl⟩⟩

theorem count_buckets (f : α → Nat) (xs : List α) (n : Nat) :
    (pass n f xs).length = xs.countP (fun a => decide (f a < n)) := by
  induction n with
  | zero => simp [pass]
  | succ n ih =>
    unfold pass at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,bucket,
      ← List.countP_eq_length_filter]
    clear ih
    induction xs with
    | nil => rfl
    | cons x xs rec =>
      rw [List.countP_cons,List.countP_cons,List.countP_cons]
      simp only [decide_eq_true_eq]
      split <;> split <;> split <;> omega

theorem anti {x y : α} (xy : Before keys x y) (yx : Before keys y x) :
    SameKey keys x y := by
  induction keys with
  | nil => simp [SameKey]
  | cons f fs ih =>
    simp only [Before] at xy yx
    have eq : f x = f y := by omega
    intro g hg
    rcases List.mem_cons.mp hg with rfl | mem
    · exact eq
    exact ih (xy.resolve_left (by omega)).2 (yx.resolve_left (by omega)).2 g mem

theorem radix_spec (ok : Fits n keys xs) :
    (∀ a, a ∈ radix n keys xs ↔ a ∈ xs) ∧
    (radix n keys xs).length = xs.length ∧
    (radix n keys xs).Pairwise (Before keys) := by
  induction keys with
  | nil =>
    refine ⟨fun _ => Iff.rfl,rfl,?_⟩
    change xs.Pairwise (Before [])
    clear ok
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (fun _ _ => trivial) ih
  | cons f fs ih =>
    obtain ⟨mem,len,order⟩ := ih (fun a ha g hg => ok a ha g (List.mem_cons_of_mem _ hg))
    have bound : ∀ x, x ∈ radix n fs xs → f x < n :=
      fun x m => ok x ((mem x).mp m) f List.mem_cons_self
    rw [radix]
    refine ⟨fun a => (mem_pass f a).trans
      ⟨fun h => (mem a).mp h.1, fun ma => ⟨(mem a).mpr ma,ok a ma f List.mem_cons_self⟩⟩,?_,?_⟩
    · rw [count_buckets,← len] -- use the length of the previous pass
      exact List.countP_eq_length.mpr fun a h => decide_eq_true (bound a h)
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro i _
        rw [bucket]
        apply (order.filter _).imp_of_mem
        intro a b ha hb ab
        have ea := of_decide_eq_true (List.mem_filter.mp ha).2
        have eb := of_decide_eq_true (List.mem_filter.mp hb).2
        exact Or.inr ⟨ea.trans eb.symm,ab⟩
      · apply List.pairwise_lt_range.imp
        intro i j lt x hx y hy
        rw [bucket] at hx hy
        have ex := of_decide_eq_true (List.mem_filter.mp hx).2
        have ey := of_decide_eq_true (List.mem_filter.mp hy).2
        exact Or.inl (ex.symm ▸ ey.symm ▸ lt)

-- Delete a record exactly when its immediate successor has the same key.
theorem same_iff {a b : α} : same keys a b = true ↔ SameKey keys a b := by
  simp [same,SameKey,List.all_eq_true]

theorem compact_spec (ord : xs.Pairwise (Before keys)) (inj : Faithful keys xs) :
    (∀ a, a ∈ compact keys xs ↔ a ∈ xs) ∧ (compact keys xs).Nodup ∧
    (compact keys xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [compact]
  | cons a xs ih =>
    cases xs with
    | nil => simp [compact]
    | cons b rest =>
      obtain ⟨front,tail⟩ := List.pairwise_cons.mp ord
      obtain ⟨mem,nd,len⟩ := ih tail (fun x hx y hy =>
        inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      rw [compact]
      by_cases test : same keys a b = true
      · have eq := inj a List.mem_cons_self b (by simp) (same_iff.mp test)
        subst b
        rw [ite_eq_left test]
        exact ⟨fun z => by rw [mem]; simp,nd,by simp only [List.length_cons] at *; omega⟩
      · rw [ite_eq_right test]
        have ne : a ≠ b := by
          intro eq
          subst b
          exact test (same_iff.mpr fun _ _ => rfl)
        have fresh : a ∉ compact keys (b::rest) := by
          intro h
          have m := (mem a).mp h
          have ma := (List.mem_cons.mp m).resolve_left ne
          have ba := (List.pairwise_cons.mp tail).1 a ma
          exact test (same_iff.mpr (anti (front b List.mem_cons_self) ba))
        exact ⟨fun z => by simp only [List.mem_cons,mem],List.nodup_cons.mpr ⟨fresh,nd⟩,
          Nat.succ_le_succ len⟩

theorem unique_spec (ok : Fits n keys xs) (inj : Faithful keys xs) :
    (∀ a, a ∈ uniqueRows n keys xs ↔ a ∈ xs) ∧ (uniqueRows n keys xs).Nodup ∧
    (uniqueRows n keys xs).length ≤ xs.length := by
  obtain ⟨mem,len,ord⟩ := radix_spec ok
  obtain ⟨eq,nd,le⟩ := compact_spec ord (fun a ha b hb =>
    inj a ((mem a).mp ha) b ((mem b).mp hb))
  exact ⟨fun a => (eq a).trans (mem a),nd,Nat.le_trans le (Nat.le_of_eq len)⟩

end CliqueCoverage.RowSort
