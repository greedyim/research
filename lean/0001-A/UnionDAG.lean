import Concrete

set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}

theorem cell_here (tx : t.R x) : cell t x x := ⟨tx,t.refl x⟩
theorem cell_le : Sub (cell t x) t.R := fun _ m => m.1

theorem same_cell (v : Valid G t) (tx : t.R x) (ty : t.R y) (s : t.same x y) :
    cell t x = cell t y := by
  funext z
  exact propext ⟨fun h => ⟨h.1,v.trans ty tx h.1 (v.sym tx ty s) h.2⟩,
    fun h => ⟨h.1,v.trans tx ty h.1 s h.2⟩⟩

theorem level_cell (b : BFS G t r d) (cx : (child G k t d i a).R x) (eq : d x = i) :
    cell (child G k t d i a) x = cell t x := by
  funext z
  apply propext
  constructor
  · rintro ⟨cz,s | path⟩
    · exact ⟨child_in z cz,s⟩
    · have bad : i+1 ≤ d x := path.1.2
      omega
  · exact fun h => ⟨solid_child b x z cx h.1 h.2,.inl h.2⟩

-- A deep block is the entire component already formed at index i+1.
theorem deep_cell (b : BFS G t r d) (cx : (child G k t d i a).R x) (lt : i < d x) :
    cell (child G k t d i a) x = zone G t d (i+1) x := by
  have rx := child_in x cx
  have hx : high t d (i+1) x := ⟨rx,lt⟩
  funext z
  apply propext
  constructor
  · rintro ⟨cz,s | path⟩
    · have rz := child_in z cz
      have hz : high t d (i+1) z := ⟨rz,b.constant x z rx rz s ▸ lt⟩
      exact ⟨hx,.step .start ⟨hx,hz,.inr (.inl s)⟩⟩
    · exact path
  · intro path
    have p := zone_span (Nat.le_succ i) (show zone G t d (i+1) x x from ⟨hx,.start⟩) path
    exact ⟨⟨cx.1,cx.2.append p.2⟩,.inr path⟩

-- One arc per proper constituent. Equal vertex sets share a semantic ID.
variable [Nonempty V] {start : V} {edges : List (V × V)}
theorem arcs_strict (L : Levels G k start edges) {e : Arc V} (m : e ∈ arcs L) :
    Proper e.2 e.1 := (mem_cut.mp m).2

theorem arc_present (conn : Connected G.edge (AllV V)) (L : Levels G k start edges)
    (g : Generated G k n t) (tx : t.R x) (lt : Proper (cell t x) t.R) :
    (t.R,cell t x) ∈ arcs L := by
  obtain ⟨p,o,h⟩ := routes_cover g start
  obtain ⟨⟨q,u,b,y⟩,mem,neg⟩ := (L n).allBlocks ⟨p,t,o,x⟩ ⟨h,tx⟩
  have eq : p = q ∧ t = u ∧ t.same x y := Classical.byContradiction neg
  obtain ⟨rfl,rfl,s⟩ := eq
  have ty : t.R y := ((L n).good _ mem).2
  apply mem_cut.mpr
  refine ⟨List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (Nat.lt_succ_of_le h.depth),
    List.mem_map.mpr ⟨_,mem,?_⟩⟩,lt⟩
  change (t.R,cell t y) = (t.R,cell t x)
  rw [same_cell (generated_valid conn g) tx ty s]

theorem add_sum (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

-- The initial call has n blocks. Each positive depth has at most 2(n-1).
theorem arc_bound (conn : Connected G.edge (AllV V)) (L : Levels G k start edges) :
    (arcs L).length ≤ G.vertices.length + k * (2 * (G.vertices.length - 1)) := by
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_flatMap]
  let f := fun j => ((L j).blocks.map wire).length
  have base : f 0 ≤ G.vertices.length := by
    simp only [f,List.length_map]
    exact root_bound (L 0).separate (L 0).good
  have pos : ∀ j, f (j+1) ≤ 2 * (G.vertices.length - 1) := by
    intro j
    simp only [f,List.length_map]
    exact block_bound conn (L _).separate (L _).good
  have aux : ∀ j, ((List.range (j+1)).map f).sum ≤
      G.vertices.length + j * (2 * (G.vertices.length - 1)) := by
    intro j
    induction j with
    | zero => simpa using base
    | succ j ih =>
      rw [List.range_succ,List.map_append,add_sum,Nat.succ_mul]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      have h := pos j
      omega
  exact aux k

-- Reflexivity implements reuse for unions with a single part.
theorem region_block (conn : Connected G.edge (AllV V)) (L : Levels G k start edges)
    (g : Generated G k n t) (tx : t.R x) : Reaches (arcs L) t.R (cell t x) := by
  by_cases sub : Sub t.R (cell t x)
  · rw [sub.eq cell_le]
    exact .refl
  exact .arc (arc_present conn L g tx ⟨cell_le,sub⟩)

-- Follow successively deeper components until the vertex is on the
-- current layer. At that point its block comes from the parent call.
theorem back_to_parent (conn : Connected G.edge (AllV V)) (L : Levels G k start edges)
    (prev : Generated G k n t) (lt : n < k) (v : Valid G t) (can : CanSplit t)
    (pos : 0 < i) (cx : (child G k t (select G k t v can).dist i a).R x) :
    Reaches (arcs L) (child G k t (select G k t v can).dist i a).R (cell t x) := by
  let d := (select G k t v can).dist
  have b := (select G k t v can).bfs
  change (child G k t d i a).R x at cx
  generalize count : d x - i = m
  induction m using Nat.strongRecOn generalizing i a with
  | ind m ih =>
    have g : Generated G k (n+1) (child G k t d i a) := .next prev lt v can pos cx.1
    have path := region_block conn L g cx
    have hx := child_sub x cx
    by_cases eq : d x = i
    · rw [level_cell b cx eq] at path
      exact path
    have deeper : i < d x := Nat.lt_of_le_of_ne hx.2 (Ne.symm eq)
    rw [deep_cell b cx deeper] at path
    have z : (child G k t d (i+1) x).R x := ⟨⟨hx.1,deeper⟩,.start⟩
    exact .trans path (ih (d x - (i+1)) (by omega) (Nat.succ_pos i) z rfl)

theorem to_leaf (conn : Connected G.edge (AllV V)) (L : Levels G k start edges)
    (g : Generated G k n t) (tx : t.R x) : Reaches (arcs L) t.R (leaf x) := by
  suffices both : Reaches (arcs L) t.R (leaf x) ∧ Reaches (arcs L) (cell t x) (leaf x)
    from both.1
  induction g with
  | start =>
    have eq : cell (initial V) x = leaf x := by
      funext z
      exact propext ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩
    have path := region_block conn L (Generated.start (G := G) (k := k)) tx
    rw [eq] at path ⊢
    exact ⟨path,.refl⟩
  | @next n t i a prev lt v can pos seed ih =>
    let d := (select G k t v can).dist
    have b := (select G k t v can).bfs
    have hx := child_sub x tx
    have old := (ih hx.1).2
    have region := (back_to_parent conn L prev lt v can pos tx).trans old
    refine ⟨region,?_⟩
    by_cases eq : d x = i
    · rw [level_cell b tx eq]
      exact old
    have deep : i < d x := Nat.lt_of_le_of_ne hx.2 (Ne.symm eq)
    rw [deep_cell b tx deep]
    have z : (child G k t d (i+1) x).R x := ⟨⟨hx.1,deep⟩,.start⟩
    exact (back_to_parent conn L prev lt v can (Nat.succ_pos i) z).trans old

end DAG
end CliqueCoverage
