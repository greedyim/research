import JobBudget
import RouteBound

namespace CliqueCoverage.Engine.Cost
open Desc
set_option autoImplicit false
variable {N q : Nat} {G : Graph (Fin N)} {p u v : Job G}

theorem rows_mem (s : Sources G) (x y : Fin N) : (x,y) ∈ allRows s ↔ G.edge x y := by
  simp [allRows,G.covers,s.mem]

theorem rows_eq (h : Prepared p) :
    letI := p.active
    p.net.rows = (allRows p.table).filter (fun e => decide (p.state.R e.1)) := by
  letI := p.active
  rw [show p.net.rows = (selectRows p.state.R p.table).rows from h]
  unfold selectRows allRows
  dsimp only
  generalize G.vertices = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.flatMap_cons,List.filter_append,← ih]
    split
    · rename_i yes
      rw [List.flatMap_cons]
      congr 1
      apply Eq.symm
      apply List.filter_eq_self.mpr
      intro a m
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact yes
    · rename_i no
      rw [(List.filter_eq_nil_iff (l := (p.table.out[x.val]).map (fun y => (x,y)))).mpr _,List.nil_append]
      intro a m
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact no

theorem local_le (h : Prepared p) : localSize p ≤ (allRows p.table).length := by
  letI := p.active
  unfold localSize
  rw [rows_eq h]
  exact List.length_filter_le _ _

def crosses (R : PredV (Fin N)) [DecidablePred R] (id : Fin N → Fin q) (e : Edge N) :=
  decide (R e.1 ∧ R e.2 ∧ id e.1 ≠ id e.2)

theorem exact_route (R : PredV (Fin N)) [DecidablePred R] (id : Fin N → Fin q)
    (es : List (Edge N)) (s : Stream N q) :
    load (route R id es s).adj = load s.adj + es.countP (crosses R id) := by
  induction es generalizing s with
  | nil => simp [route]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [route,ih,List.countP_cons]
    by_cases rx : R x <;> by_cases ry : R y <;> by_cases eq : id x = id y <;>
      simp [send,crosses,rx,ry,eq,load_push] <;> omega

open Classical in
noncomputable def live (p : Job G) (e : Edge N) := decide (LiveEdge G p.state e.1 e.2)

theorem live_iff (p : Job G) (e : Edge N) :
    live p e = true ↔ LiveEdge G p.state e.1 e.2 := by simp [live]

theorem slots_count (h : Prepared p) :
    lengthQ p = (allRows p.table).countP (live p) := by
  letI := p.active
  let b := (pack p).view
  change load (route p.state.R b.id p.net.rows (emptyStream N (pack p).q)).adj = _
  rw [exact_route]
  simp only [emptyStream,load_empty,Nat.zero_add,rows_eq h,List.countP_eq_length_filter,
    List.filter_filter]
  congr 1
  apply List.filter_congr
  rintro ⟨x,y⟩ mem
  have e := (rows_mem _ x y).mp mem
  apply Bool.eq_iff_iff.mpr
  rw [live_iff]
  by_cases rx : p.state.R x
  · by_cases ry : p.state.R y
    · simp [crosses,LiveEdge,e,rx,ry,b.same x y rx ry]
    · simp [crosses,LiveEdge,ry]
  · simp [crosses,LiveEdge,rx]

def SeparateEdges (p u : Job G) :=
  ∀ x y, LiveEdge G p.state x y → LiveEdge G u.state x y → False

variable [DecidableRel G.edge] {law : LevelLaw N} {k : Nat}

theorem kids_apart (p : Job G) (law : LevelLaw N) (k : Nat) :
    (spawn law k p).Pairwise SeparateEdges := by
  apply List.Pairwise.imp_of_mem _ (siblings law k p)
  intro u v mu mv diff x y e e'
  obtain ⟨i,h⟩ := (spawned mu).1
  obtain ⟨j,g⟩ := (spawned mv).1
  have ij := (edge_level h e).2.trans (edge_level g e').2.symm
  subst j
  exact diff ((h.from_seed e.2.1).trans (g.from_seed e'.2.1).symm)

theorem parent_live (m : u ∈ spawn law k p) {x y : Fin N} (e : LiveEdge G u.state x y) :
    LiveEdge G p.state x y := by
  obtain ⟨_,h⟩ := (spawned m).1
  exact (edge_level h e).1

theorem layer_apart (law : LevelLaw N) (k : Nat)
    (conn : Connected G.edge (fun _ => True)) (s : Fin N) (n : Nat) :
    (jobs law k conn s n).Pairwise SeparateEdges := by
  induction n with
  | zero => simp [jobs]
  | succ n ih =>
    change ((jobs law k conn s n).flatMap (spawn law k)).Pairwise SeparateEdges
    rw [List.pairwise_flatMap]
    refine ⟨fun p _ => kids_apart p law k,?_⟩
    apply List.Pairwise.imp _ ih
    intro a b sep u mu v mv x y e e'
    exact sep _ _ (parent_live mu e) (parent_live mv e')

theorem layer_ready (law : LevelLaw N) (k : Nat)
    (conn : Connected G.edge (fun _ => True)) (s : Fin N) (n : Nat)
    (m : p ∈ jobs law k conn s n) : Prepared p ∧ p.table = sources G := by
  induction n generalizing p with
  | zero =>
    change p ∈ [start conn s] at m
    rw [List.mem_singleton] at m
    subst p; exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,ma,mp⟩ := List.mem_flatMap.mp m
    exact ⟨(spawned mp).2.2,(spawned mp).2.1.trans (ih ma).2⟩

omit [DecidableRel G.edge] in
theorem once {xs : List (Job G)} (sep : xs.Pairwise SeparateEdges) (e : Edge N) :
    (xs.map fun u => if live u e then 1 else 0).sum ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    rw [List.map_cons,List.sum_cons]
    split
    · rename_i hit
      have miss : ∀ v ∈ us, ¬ live v e = true := fun v mv b =>
        head v mv _ _ ((live_iff _ _).mp hit) ((live_iff _ _).mp b)
      have zero : (us.map fun v => if live v e then 1 else 0).sum = 0 := by
        clear head tail ih sep
        induction us with
        | nil => rfl
        | cons a l ind =>
          rw [List.map_cons,List.sum_cons,ite_eq_right (miss a List.mem_cons_self),
            ind (fun v h => miss v (List.mem_cons_of_mem _ h))]
      simp only [zero,Nat.add_zero,Nat.le_refl]
    · rw [Nat.zero_add]; exact ih tail

omit [DecidableRel G.edge] in
theorem counts {xs : List (Job G)} (sep : xs.Pairwise SeparateEdges) (es : List (Edge N)) :
    (xs.map fun u => es.countP (live u)).sum ≤ es.length := by
  induction es with
  | nil => clear sep; induction xs <;> simp_all
  | cons e es ih =>
    have step : (xs.map fun u => (e::es).countP (live u)).sum =
        (xs.map fun u => es.countP (live u)).sum +
        (xs.map fun u => if live u e then 1 else 0).sum := by
      clear sep ih
      induction xs with
      | nil => rfl
      | cons x xs ind =>
        simp only [List.map_cons,List.sum_cons]
        rw [ind,List.countP_cons]
        omega
    rw [step,List.length_cons]
    exact Nat.add_le_add ih (once sep e)

theorem layer_edges (law : LevelLaw N) (k : Nat)
    (conn : Connected G.edge (fun _ => True)) (s : Fin N) (n : Nat) :
    ((jobs law k conn s n).map lengthQ).sum ≤ (allRows (sources G)).length := by
  have e : (jobs law k conn s n).map lengthQ =
      (jobs law k conn s n).map fun u => (allRows (sources G)).countP (live u) := by
    apply List.map_congr_left
    intro u m
    obtain ⟨r,t⟩ := layer_ready law k conn s n m
    rw [slots_count r,t]
  rw [e]
  exact counts (layer_apart law k conn s n) _

end CliqueCoverage.Engine.Cost
