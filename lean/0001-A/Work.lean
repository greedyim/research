import Trace

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}

-- Logical events in a table implementation of stable radix sort.
-- One scatter per input row, one visit per bucket, one gather per output row.
-- The abstract functions in Radix.lean do not prescribe a RAM implementation.
namespace RowSort
variable {α : Type} {n : Nat} {keys : List (α → Nat)} {xs : List α}

theorem pass_cost (ok : Fits n keys xs) :
    passesCost n keys xs = keys.length * (n + 2 * xs.length) := by
  induction keys with
  | nil => simp [passesCost]
  | cons f fs ih =>
    have prev : Fits n fs xs := fun a ma g mg => ok a ma g (List.mem_cons_of_mem _ mg)
    have len := (radix_spec ok).2.1
    rw [radix] at len
    simp only [passesCost,ih prev,len,(radix_spec prev).2.1,List.length_cons,Nat.succ_mul]
    omega

theorem scan_cost (keys : List (α → Nat)) (xs : List α) :
    scanCost keys xs ≤ keys.length * xs.length := by
  have per : ∀ a b, compareCost keys a b ≤ keys.length := by
    intro a b
    induction keys with
    | nil => exact Nat.zero_le _
    | cons f fs ih =>
      rw [compareCost,List.length_cons]
      split <;> omega
  induction xs with
  | nil => simp [scanCost]
  | cons a l ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons b l =>
      rw [scanCost,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add ih (per a b)

theorem sort_bound (ok : Fits n keys xs) :
    sortCost n keys xs ≤ keys.length * (n + 3 * xs.length) := by
  have scan := scan_cost keys (radix n keys xs)
  rw [(radix_spec ok).2.1] at scan
  rw [sortCost,pass_cost ok,show 3 * xs.length = 2 * xs.length + xs.length by omega,
    ← Nat.add_assoc,Nat.mul_add _ _ xs.length]
  exact Nat.add_le_add_left scan _

end RowSort

-- A pair (R,u) is a reference to row R, stored at vertex u.
-- Bad rows may be discarded early. Counting all their probes is an upper bound.
theorem refs_mem {u : V} :
    (R,u) ∈ refs G rs ↔ R ∈ rs ∧ Boundary G R u := by
  unfold refs
  simp only [List.mem_flatMap,List.mem_map,mem_cut,G.covers,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨_,m,_,b,rfl,rfl⟩
    exact ⟨m,b⟩
  · exact fun h => ⟨_,h.1,_,h.2,rfl,rfl⟩

theorem batch_correct (h : R ∈ rs) :
    (∀ u, (R,u) ∈ refs G rs → markOK G R u) ↔ Clique G (Boundary G R) :=
  ⟨fun test u v bu bv ne => test u (refs_mem.mpr ⟨h,bu⟩) v bv ne,
    fun c u m v bv ne => c u v (refs_mem.mp m).2 bv ne⟩

theorem ref_bound (ok : ∀ R, R ∈ rs → size G (Boundary G R) ≤ k) :
    (refs G rs).length ≤ rs.length * k := by
  unfold refs
  rw [List.length_flatMap]
  apply sum_cap
  intro T mt
  simp only [List.length_map,cutList,← List.countP_eq_length_filter]
  exact ok T mt

theorem probe_bound (ok : ∀ R, R ∈ rs → size G (Boundary G R) ≤ k) :
    probes G rs ≤ rs.length * k * k := by
  have cap := ref_bound ok
  apply Nat.le_trans _ (Nat.mul_le_mul_right k cap)
  apply sum_cap
  rintro ⟨R,u⟩ m
  exact ok R (refs_mem.mp m).1

theorem not_root (s : RawRegion G k R) : R ≠ AllV V := by
  rintro rfl
  obtain ⟨_,_,_,_,_,pos,_⟩ := s
  have eq : size G (Boundary G (AllV V)) = 0 :=
    List.countP_eq_zero.mpr fun _ _ h => (of_decide_eq_true h).1 trivial
  omega

variable [Nonempty V] {pick : ChoiceRel V}

theorem compressed_cap (cat : Catalog G k rs) :
    (compress G rs).length ≤ 2 * (G.vertices.length - 1) := by
  obtain ⟨mem,nd,_⟩ := compression cat.seen
  have diff : AllV V ∉ compress G rs :=
    fun h => not_root ((cat _).mp ((mem _).mp h)) rfl
  have count := generated_count (G := G) (k := k) (List.nodup_cons.mpr ⟨diff,nd⟩)
    (by
      intro T m
      rcases List.mem_cons.mp m with rfl | h
      · exact ⟨_,_,.start,rfl⟩
      exact cat.seen T ((mem T).mp h))
  rw [List.length_cons] at count
  omega

theorem compressed_sizes (cat : Catalog G k rs) :
    ∀ T, T ∈ compress G rs → size G (Boundary G T) ≤ k := by
  intro T m
  obtain ⟨_,_,_,_,_,_,bound⟩ := (cat T).mp ((compression cat.seen).1 T |>.mp m)
  exact bound

theorem batch_bound (cat : Catalog G k rs) :
    probes G (compress G rs) ≤ 2 * (G.vertices.length - 1) * k * k :=
  Nat.le_trans (probe_bound (compressed_sizes cat))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (compressed_cap cat)))

theorem tree_bound (conn : Connected G.edge (AllV V)) (cat : Catalog G k rs) :
    (treeList G rs).length ≤ G.vertices.length :=
  bag_count conn (tree_spec cat).2 (fun T m => ((tree_spec cat).1 T).mp m)

theorem survivor_bound (conn : Connected G.edge (AllV V)) (cat : Catalog G k rs)
    (pick : ChoiceRel V) :
    (survivingRows G k pick rs).length ≤ G.vertices.length - 1 := by
  have h := tree_bound conn cat
  have no : ¬ (∃ P, Link G k (AllV V) P ∧ ¬ pick P (AllV V)) := by
    rintro ⟨P,l,_⟩
    exact l.lt.2 (fun _ _ => trivial)
  unfold survivingRows
  rw [List.length_map]
  unfold treeList at *
  simp only [cutList,List.filter_cons,decide_eq_true_eq,ite_eq_right no,List.length_cons] at *
  apply Nat.le_trans (List.length_filter_le _ _)
  omega

theorem separator_count (conn : Connected G.edge (AllV V)) (pol : Policy G k pick)
    (cat : Catalog G k rs) :
    (separatorRows G k pick rs).length ≤ G.vertices.length - 1 :=
  Nat.le_trans (emit_spec (G := G) (k := k)
    (fun T h => ((survivors_spec conn pol cat T).mp h).1.2)).2.2
    (survivor_bound conn cat pick)

-- Total vertex entries across all retained bags.
omit [Nonempty V] in
theorem owned_sum (nd : rs.Nodup) (good : ∀ R, R ∈ rs → Node G k R) :
    (rs.map (fun R => size G (Own G k R))).sum ≤ G.vertices.length := by
  let f := fun R => cutList (Own G k R) G.vertices
  have one : (rs.flatMap f).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => cut_nd _ G.nodup,?_⟩
    apply List.Pairwise.imp_of_mem _ nd
    intro T U mt mu ne x mx y my eq
    subst y
    exact ne (owner_unique (good T mt) (good U mu) (mem_cut.mp mx).2 (mem_cut.mp my).2)
  have bound := packing G.vertices Eq one
    (fun x _ => ⟨x,G.covers x,rfl⟩) (fun _ _ _ ne a b => ne (a.trans b.symm))
  rw [List.length_flatMap] at bound
  simpa only [f,cutList,← List.countP_eq_length_filter,size,tally] using bound

omit [Nonempty V] in
theorem bag_entries (good : ∀ R, R ∈ rs → Node G k R) :
    (rs.map (fun R => size G (Bag G k R))).sum ≤
    (rs.map (fun R => size G (Own G k R))).sum + rs.length * k := by
  induction rs with
  | nil => simp
  | cons R rs ih =>
    have rest := ih (fun T m => good T (List.mem_cons_of_mem R m))
    have sub : Sub (Own G k R) (Bag G k R) := fun _ h => .inl h
    have eq := size_split G sub
    have le : Sub (fun z => Bag G k R z ∧ ¬ Own G k R z) (Boundary G R) :=
      fun _ h => h.1.resolve_left h.2
    have b := Nat.le_trans (tally_mono le G.vertices) (good R List.mem_cons_self).small.2
    change size G (fun z => Bag G k R z ∧ ¬ Own G k R z) ≤ k at b
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem atom_entries (conn : Connected G.edge (AllV V)) (cat : Catalog G k rs)
    (pick : ChoiceRel V) :
    entries G (atomRows G k pick rs) ≤ G.vertices.length + G.vertices.length * k := by
  let l := cutList (fun P => ∀ C, ¬ pick P C) (treeList G rs)
  have good : ∀ R, R ∈ l → Node G k R :=
    fun R h => ((tree_spec cat).1 R).mp (mem_cut.mp h).1
  have len : l.length ≤ G.vertices.length :=
    Nat.le_trans (List.length_filter_le _ _) (tree_bound conn cat)
  have own := owned_sum (cut_nd _ (tree_spec cat).2) good
  unfold entries atomRows
  rw [List.map_map]
  exact Nat.le_trans (bag_entries good) (Nat.add_le_add own (Nat.mul_le_mul_right _ len))

theorem separator_entries (conn : Connected G.edge (AllV V)) (pol : Policy G k pick)
    (cat : Catalog G k rs) :
    entries G (separatorRows G k pick rs) ≤ (G.vertices.length - 1) * k :=
  Nat.le_trans (sum_cap (size G) _ k
    (fun S m => (((lists_exact conn pol cat).1 S).mp m).1.2))
    (Nat.mul_le_mul_right k (separator_count conn pol cat))

end CliqueCoverage
