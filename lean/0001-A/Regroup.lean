import Metadata
import Buffer

set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}

-- Serialize a stored tag. A single none event denotes a forbidden tag.
theorem events_none (G : Graph V) (s : Tag V) : none ∈ events G s ↔ s = none := by
  cases s <;> simp [events]

theorem events_some (G : Graph V) (s : PredV V) (x : V) :
    some x ∈ events G (some s) ↔ s x := by
  simp [events,mem_cut,G.covers]

theorem no_extra (G : Graph V) (k : Nat) (w : V → Tag V) (A real : PredV V) :
    aggregate G k w A (empty V) real = inheritTag G k w A := by
  simp [aggregate,inheritTag,empty]

theorem contents_sub {w : V → Tag V} (sub : Sub A B) :
    Sub (contents w A) (contents w B) := by
  rintro x ⟨u,m,h⟩
  exact ⟨u,sub u m,h⟩

theorem inherited_failure {w : V → Tag V} (sub : Sub A B)
    (bad : inheritTag G k w A = none) : inheritTag G k w B = none := by
  unfold inheritTag cap at *
  split at bad
  · rename_i fail
    refine ite_eq_left ?_
    rcases fail with large | ⟨x,ax,none⟩
    · exact .inl (Nat.lt_of_lt_of_le large (tally_mono (contents_sub sub) _))
    · exact .inr ⟨x,sub x ax,none⟩
  · contradiction

-- Regrouping all old labels via intermediate capped tags is exact.
-- No disjointness assumption is needed, even when k = 0.
theorem regroup [DecidableEq V] (G : Graph V) (k : Nat) (w : V → Tag V)
    (xs : List (PredV V)) :
    readTag (process k (xs.flatMap fun B => events G (inheritTag G k w B))) =
      inheritTag G k w (joined xs) := by
  rw [process_tag G]
  by_cases bad : ∃ B, B ∈ xs ∧ inheritTag G k w B = none
  · obtain ⟨T,m,fail⟩ := bad
    have sub : Sub T (joined xs) := fun y ty => ⟨T,m,ty⟩
    rw [inherited_failure sub fail]
    exact ite_eq_left (Or.inr (List.mem_flatMap.mpr ⟨T,m,(events_none G _).mpr fail⟩))
  have good : ∀ B, B ∈ xs → inheritTag G k w B = some (contents w B) := by
    intro T mt
    unfold inheritTag cap
    exact ite_eq_right (fun h => bad ⟨T,mt,ite_eq_left h⟩)
  have clean : ¬ poisoned w (joined xs) := by
    rintro ⟨x,⟨T,m,tx⟩,h⟩
    exact bad ⟨T,m,ite_eq_left (Or.inr ⟨x,tx,h⟩)⟩
  have ok : none ∉ xs.flatMap (fun B => events G (inheritTag G k w B)) := by
    intro h
    obtain ⟨T,m,f⟩ := List.mem_flatMap.mp h
    exact bad ⟨T,m,(events_none G _).mp f⟩
  have eq : values (xs.flatMap fun B => events G (inheritTag G k w B)) =
      contents w (joined xs) := by
    funext z
    apply propext
    constructor
    · intro h
      obtain ⟨T,m,e⟩ := List.mem_flatMap.mp h
      rw [good T m,events_some] at e
      exact contents_sub (fun u tu => ⟨T,m,tu⟩ : Sub T (joined xs)) z e
    · rintro ⟨u,⟨T,m,tu⟩,hz⟩
      apply List.mem_flatMap.mpr
      refine ⟨T,m,?_⟩
      rw [good T m,events_some]
      exact ⟨u,tu,hz⟩
  rw [eq,propext (iff_of_false ok clean)]
  rfl

theorem tag_fits (gen : Generated G k n t) (x : V) (good : ¬ t.bad x) :
    size G (label G t x) ≤ k := by
  cases gen with
  | start =>
    have eq : size G (label G (initial V) x) = 0 :=
      List.countP_eq_zero.mpr fun _ _ h => (of_decide_eq_true h).1 trivial
    omega
  | next => exact Nat.le_of_not_lt (fun h => good (.inl h))

theorem inherit_cell (gen : Generated G k n t) (val : Valid G t) (tx : t.R x) :
    inheritTag G k (tag G t) (cell t x) = tag G t x := by
  by_cases bad : t.bad x
  · have nx : tag G t x = none := ite_eq_left bad
    rw [nx]
    exact ite_eq_left (Or.inr ⟨x,cell_here tx,nx⟩)
  have clean : ¬ poisoned (tag G t) (cell t x) := by
    intro h
    obtain ⟨u,m,bu⟩ := poisoned_iff.mp h
    exact bad (bad_shared val gen tx m.1 m.2 bu)
  have good : tag G t x = some (label G t x) := ite_eq_right bad
  have eq : contents (tag G t) (cell t x) = label G t x := by
    funext z
    apply propext
    constructor
    · rintro ⟨u,m,S,h,sz⟩
      have ok : ¬ t.bad u := fun bu => bad (bad_shared val gen tx m.1 m.2 bu)
      rw [tag,ite_eq_right ok] at h
      cases h
      rw [label_cell G t x,same_cell val tx m.1 m.2,← label_cell]
      exact sz
    · exact fun h => ⟨x,cell_here tx,_,good,h⟩
  unfold inheritTag
  rw [eq,good]
  exact ite_eq_right (fun h => h.elim (Nat.not_lt_of_ge (tag_fits gen x bad)) clean)

-- Serialize an old tag and add discarded neighbor events. Repetitions
-- in the neighbor list are allowed, as parallel edges can occur.
theorem level_events [DecidableEq V] (gen : Generated G k n t) (v : Valid G t)
    (b : BFS G t r d) (cx : (child G k t d i a).R x) (level : d x = i)
    (ys : List V) (mem : ∀ y, y ∈ ys ↔ lower G t d i (cell t x) y) :
    readTag (process k (events G (tag G t x) ++ ys.map (notify t))) =
      tag G (child G k t d i a) x := by
  rw [update_level gen v b cx level]
  apply stream_exact
  constructor
  · rw [List.mem_append,events_none,List.mem_map]
    simp only [poisoned,leaf,mem,notify]
    simp
  · intro ok z
    rw [values,List.mem_append,List.mem_map]
    simp only [contents,leaf,mem]
    have old : tag G t x ≠ none :=
      fun h => ok (List.mem_append.mpr (.inl ((events_none G _).mpr h)))
    have real : ∀ y, lower G t d i (cell t x) y → t.real y := by
      intro y m
      exact Classical.byContradiction fun no => ok
        (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,(mem y).mpr m,ite_eq_right no⟩)))
    cases h : tag G t x with
    | none => exact False.elim (old h)
    | some S =>
      rw [events_some]
      have eq : (∃ y, lower G t d i (cell t x) y ∧ notify t y = some z) ↔
          lower G t d i (cell t x) z := by
        constructor
        · rintro ⟨y,m,e⟩
          rw [notify,ite_eq_left (real y m)] at e
          exact Option.some.inj e ▸ m
        · exact fun m => ⟨z,m,ite_eq_left (real z m)⟩
      rw [eq]
      simp [h]

variable [Nonempty V] {start : V} {edges : List (V × V)}

-- When forming the deep block at level i, use the parts of the actual
-- call for i+1. Each part carries its inherited (pre-update) tag.
theorem deep_events [DecidableEq V] (conn : Connected G.edge (AllV V))
    (L : Levels G k start edges) (prev : Generated G k n t) (lt : n < k)
    (v : Valid G t) (can : CanSplit t)
    (cx : (child G k t (select G k t v can).dist i a).R x)
    (deep : i < (select G k t v can).dist x) :
    let d := (select G k t v can).dist
    let next := child G k t d (i+1) x
    ∃ p o, Route G k start (n+1) p next o ∧
      readTag (process k ((parts (L (n+1)) p next).flatMap
        fun B => events G (inheritTag G k (tag G t) B))) =
        tag G (child G k t d i a) x := by
  let d := (select G k t v can).dist
  have g : Generated G k (n+1) (child G k t d (i+1) x) :=
    .next prev lt v can (Nat.succ_pos i) ⟨child_in _ cx,deep⟩
  obtain ⟨p,o,h⟩ := routes_cover g start
  refine ⟨p,o,h,?_⟩
  rw [regroup G, (partition conn (L _) h).2,
      update_deep v (select G k t v can).bfs cx deep,no_extra]
  rfl

end DAG
end CliqueCoverage
