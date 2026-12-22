import SweepTags

set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}

-- One epoch of a mark table. A forbidden input is represented by none.
-- Once overflow occurs the whole buffer can be discarded in paper A.
theorem size_from_ids {xs : List V} (nd : xs.Nodup) (eq : ∀ z, z ∈ xs ↔ A z)
    (G : Graph V) : size G A = xs.length := by
  have mem : ∀ x, x ∈ cutList A G.vertices ↔ x ∈ xs :=
    fun z => mem_cut.trans ⟨fun h => (eq z).mpr h.2,fun m => ⟨G.covers z,(eq z).mp m⟩⟩
  have aux : ∀ l t : List V, l.Nodup → (∀ x, x ∈ l → x ∈ t) → l.length ≤ t.length :=
    fun _ t n h => packing t Eq n (fun z m => ⟨z,h z m,rfl⟩)
      (fun _ _ _ ne a b => ne (a.trans b.symm))
  have len := Nat.le_antisymm (aux _ _ (cut_nd A G.nodup) (fun z => (mem z).mp))
    (aux _ _ nd (fun z => (mem z).mpr))
  simpa only [cutList,← List.countP_eq_length_filter,size,tally] using len

theorem represented_size {es : List (Option V)} {b : Buffer V}
    (ok : Represents k es b) (G : Graph V) : size G (values es) = b.count :=
  (size_from_ids ok.2.1 ok.2.2.2.2.2 G).trans ok.2.2.1.symm

theorem append_correct [DecidableEq V] {es : List (Option V)} {buf : Option (Buffer V)}
    (h : Correct G k es buf) (e : Option V) : Correct G k (es ++ [e]) (addEvent k buf e) := by
  cases buf with
  | none =>
    change k < size G (values (es ++ [e])) ∨ none ∈ es ++ [e]
    have le : Sub (values es) (values (es ++ [e])) :=
      fun _ m => List.mem_append.mpr (.inl m)
    exact Or.imp (fun big => Nat.lt_of_lt_of_le big (tally_mono le G.vertices))
      (fun m => List.mem_append.mpr (.inl m)) h
  | some b =>
    change Represents k es b at h
    have card := represented_size h G
    obtain ⟨clean,nd,count,le,marked,mem⟩ := h
    cases e with
    | none => exact Or.inr (List.mem_append.mpr (.inr List.mem_cons_self))
    | some z =>
      have clean' : none ∉ es ++ [some z] := by simp [clean]
      have next : ∀ x, values (es ++ [some z]) x ↔ values es x ∨ x = z :=
        fun x => by simp [values]
      rw [addEvent,insertID]
      split
      · rename_i hit
        have present := (marked z).mp hit
        refine ⟨clean',nd,count,le,marked,?_⟩
        intro x
        rw [next,← mem]
        exact ⟨Or.inl,fun m => m.elim id (fun eq => eq.symm ▸ present)⟩
      · rename_i miss
        have absent : z ∉ b.ids := fun m => miss ((marked z).mpr m)
        split
        · rename_i room
          refine ⟨clean',List.nodup_cons.mpr ⟨absent,nd⟩,?_,room,?_,?_⟩
          · simp [count]
          · intro x
            by_cases eq : x = z <;> simp [eq,marked]
          · intro x
            rw [next,List.mem_cons,mem,or_comm]
        · rename_i full
          have sub : Sub (values es) (values (es ++ [some z])) :=
            fun x m => (next x).mpr (.inl m)
          have bigger : size G (values es) < size G (values (es ++ [some z])) :=
            strictly sub ((next z).mpr (.inr rfl)) (fun m => absent ((mem z).mpr m))
          exact Or.inl (by omega)

theorem process_correct [DecidableEq V] (G : Graph V) (k : Nat) (es : List (Option V)) :
    Correct G k es (process k es) := by
  suffices go : ∀ xs : List (Option V), Correct G k xs.reverse (process k xs.reverse) by
    simpa using go es.reverse
  intro xs
  induction xs with
  | nil =>
    change Represents k [] (fresh V)
    simp [Represents,values,fresh]
  | cons e xs ih =>
    rw [List.reverse_cons,process,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact append_correct ih e

theorem process_tag [DecidableEq V] (G : Graph V) (k : Nat) (es : List (Option V)) :
    readTag (process k es) = cap G k (values es) (none ∈ es) := by
  have h := process_correct G k es
  cases e : process k es with
  | none =>
    rw [e] at h
    exact (ite_eq_left h).symm
  | some b =>
    rw [e] at h
    change Represents k es b at h
    have le := Nat.le_trans (Nat.le_of_eq (represented_size h G)) h.2.2.2.1
    have no : ¬ (k < size G (values es) ∨ none ∈ es) :=
      fun bad => bad.elim (Nat.not_lt_of_ge le) h.1
    rw [cap,ite_eq_right no]
    exact congrArg some (funext fun z => propext (h.2.2.2.2.2 z))

-- Order and repetitions are unrestricted. If a poison event occurs,
-- missing vertex events do not matter.
theorem stream_exact [DecidableEq V] {es : List (Option V)} {w : V → Tag V}
    {E real : PredV V} (h : Stream w A E real es) (G : Graph V) (k : Nat) :
    readTag (process k es) = aggregate G k w A E real := by
  rw [process_tag G,aggregate]
  by_cases bad : none ∈ es
  · unfold cap
    rw [ite_eq_left (Or.inr bad),ite_eq_left (Or.inr (h.1.mp bad))]
  have eq : values es = fun x => contents w A x ∨ E x := funext fun x => propext (h.2 bad x)
  rw [eq,propext h.1]

#guard labelIDs 2 [some 4,some 7,some 4] == some [7,4]
#guard labelIDs 2 [some 4,some 7,some 8,some 4] == none
#guard labelIDs 3 [some 4,none,some 7] == none
#guard labelIDs 0 [some 1] == none
#guard labelIDs (V := Nat) 0 [] == some []

end DAG
end CliqueCoverage
