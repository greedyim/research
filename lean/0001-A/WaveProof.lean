import Frontier
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {q i : Nat} {s : Wave q} {a : Adj q} {d : Fin q → Nat}

structure Batch (i : Nat) (s : Wave q) : Prop where
  nd : s.front.Nodup
  exactFront : ∀ x : Fin q, x ∈ s.front ↔ s.dist[x.val] = some i

def put (i : Nat) (x : Fin q) (s : Wave q) : Wave q :=
  if s.dist[x.val].isSome then {s with visits := s.visits + 1} else
    ⟨s.dist.set x.val (some i), x :: s.front, s.visits + 1⟩

theorem put_spec (h : Batch i s) (x : Fin q) :
    Batch i (put i x s) ∧ (put i x s).visits = s.visits + 1 ∧
    ∀ y : Fin q, (put i x s).dist[y.val] =
      if y = x ∧ s.dist[y.val] = none then some i else s.dist[y.val] := by
  unfold put
  cases atx : s.dist[x.val] with
  | some j =>
    simp only [Option.isSome_some,ite_true]
    refine ⟨⟨h.nd,h.exactFront⟩,trivial,?_⟩
    intro y
    by_cases e : y = x
    · subst y; simp [atx]
    · simp [e]
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
    refine ⟨⟨List.nodup_cons.mpr ⟨?_,h.nd⟩,?_⟩,trivial,?_⟩
    · simp [h.exactFront,atx]
    · intro y
      by_cases e : y = x
      · subst y; simp
      · have ne : x.val ≠ y.val := fun w => e (Fin.ext w.symm)
        simp [e,h.exactFront,Vector.getElem_set_ne _ _ ne]
    · intro y
      by_cases e : y = x
      · subst y; simp [atx]
      · have ne : x.val ≠ y.val := fun w => e (Fin.ext w.symm)
        simp [e,Vector.getElem_set_ne _ _ ne]

theorem scan_spec (h : Batch i s) (xs : List (Fin q)) :
    Batch i (scan i xs s) ∧ (scan i xs s).visits = s.visits + xs.length ∧
    ∀ y : Fin q, (scan i xs s).dist[y.val] =
      if y ∈ xs ∧ s.dist[y.val] = none then some i else s.dist[y.val] := by
  induction xs generalizing s with
  | nil => simp [scan,h]
  | cons x xs ih =>
    have eq : scan i (x::xs) s = scan i xs (put i x s) := by
      rw [scan]; unfold put; split <;> rfl
    rw [eq]
    obtain ⟨hb,vc,upd⟩ := put_spec h x
    obtain ⟨hs,vs,us⟩ := ih hb
    refine ⟨hs,by rw [vs,vc,List.length_cons]; omega,?_⟩
    intro y
    simp only [us,upd,List.mem_cons]
    grind

theorem expand_spec (h : Batch i s) (xs : List (Fin q)) (a : Adj q) :
    Batch i (expand a i xs s) ∧
    (expand a i xs s).visits = s.visits + xs.length + slots a xs ∧
    ∀ y : Fin q, (expand a i xs s).dist[y.val] =
      if y ∈ xs.flatMap (fun x => a[x.val]) ∧ s.dist[y.val] = none
      then some i else s.dist[y.val] := by
  induction xs generalizing s with
  | nil => simp [expand,slots,h]
  | cons x xs ih =>
    rw [expand]
    have h' : Batch i {s with visits := s.visits + 1} := ⟨h.nd,h.exactFront⟩
    obtain ⟨hb,vc,upd⟩ := scan_spec h' a[x.val]
    obtain ⟨hs,vs,us⟩ := ih hb
    refine ⟨hs,?_,?_⟩
    · rw [vs,vc]; simp only [slots,List.map_cons,List.sum_cons,List.length_cons]; omega
    · intro y
      simp only [us,upd,List.flatMap_cons,List.mem_append]
      grind

structure Metric (a : Adj q) (d : Fin q → Nat) : Prop where
  lip : ∀ x y : Fin q, y ∈ a[x.val] → d y ≤ d x + 1
  prev : ∀ y, d y ≠ 0 → ∃ x : Fin q, y ∈ a[x.val] ∧ d x + 1 = d y

structure AtLevel (d : Fin q → Nat) (i : Nat) (s : Wave q) : Prop where
  nd : s.front.Nodup
  mem : ∀ x, x ∈ s.front ↔ d x = i
  tab : ∀ x : Fin q, s.dist[x.val] = if d x ≤ i then some (d x) else none

theorem advance (h : AtLevel d i s) (m : Metric a d) :
    let t := expand a (i+1) s.front {s with front := []}
    AtLevel d (i+1) t ∧ t.visits = s.visits + s.front.length + slots a s.front := by
  have empty : Batch (i+1) {s with front := []} := by
    refine ⟨by simp,?_⟩
    intro x
    simp only [List.not_mem_nil,h.tab]
    split <;> simp <;> omega
  obtain ⟨batch,v,u⟩ := expand_spec empty s.front a
  have val (y : Fin q) : (expand a (i+1) s.front {s with front := []}).dist[y.val] =
      if d y ≤ i+1 then some (d y) else none := by
    simp only [u,h.tab]
    by_cases old : d y ≤ i
    · simp [old]; omega
    by_cases now : d y = i+1
    · obtain ⟨x,e,p⟩ := m.prev y (by omega)
      have hit : y ∈ s.front.flatMap (fun x => a[x.val]) := List.mem_flatMap.mpr
        ⟨x,(h.mem x).mpr (by omega),e⟩
      simp [hit,now]
    · have miss : y ∉ s.front.flatMap (fun x => a[x.val]) := by
        intro hy
        obtain ⟨x,hx,e⟩ := List.mem_flatMap.mp hy
        have l := m.lip x y e
        have eq := (h.mem x).mp hx
        omega
      simp [miss,old,show ¬ d y ≤ i+1 by omega]
  refine ⟨⟨batch.nd,?_,val⟩,v⟩
  intro x
  rw [batch.exactFront,val]
  split <;> simp <;> omega

theorem no_gap (m : Metric a d) (x : Fin q) (le : i ≤ d x) :
    ∃ y, d y = i := by
  suffices ∀ n, ∀ y, d y = i+n → ∃ z, d z = i from
    this (d x-i) x (by omega)
  intro n
  induction n with
  | zero => exact fun y hy => ⟨y,hy⟩
  | succ n ih =>
    intro y hy
    obtain ⟨z,_,p⟩ := m.prev y (by omega)
    exact ih z (by omega)

theorem sum_perm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g

theorem done {rest : List (Fin q)} (h : AtLevel d i s)
    (mem : ∀ x, x ∈ rest ↔ i ≤ d x) (nil : rest = []) : (∀ x : Fin q, s.dist[x.val] = some (d x)) ∧
      s.visits = s.visits + rest.length + slots a rest := by
    refine ⟨?_,by simp [nil,slots]⟩
    intro x
    have lt : ¬ i ≤ d x := fun b => List.not_mem_nil (nil ▸ (mem x).mpr b)
    rw [h.tab,ite_eq_left (by omega)]

theorem loop_spec (m : Metric a d) (fuel : Nat) (rest : List (Fin q)) (h : AtLevel d i s)
    (nd : rest.Nodup) (mem : ∀ x, x ∈ rest ↔ i ≤ d x) (enough : rest.length ≤ fuel) :
    let out := loop a fuel i s
    (∀ x : Fin q, out.dist[x.val] = some (d x)) ∧
    out.visits = s.visits + rest.length + slots a rest := by
  induction fuel generalizing s i rest with
  | zero => exact done h mem (List.length_eq_zero_iff.mp (by omega))
  | succ fuel ih =>
    rw [loop]
    split
    · rename_i empty
      have nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons x xs =>
          obtain ⟨y,eq⟩ := no_gap m x ((mem x).mp (by simp))
          have hy := (h.mem y).mpr eq
          simp [List.isEmpty_iff.mp empty] at hy
      exact done h mem nil
    · rename_i non
      let tail := rest.filter fun x => decide (i+1 ≤ d x)
      have mt (x : Fin q) : x ∈ tail ↔ i+1 ≤ d x := by
        simp only [tail,List.mem_filter,mem,decide_eq_true_eq]; omega
      have nt : tail.Nodup := List.Pairwise.filter _ nd
      have dis : (s.front ++ tail).Nodup := by
        refine List.nodup_append.mpr ⟨h.nd,nt,?_⟩
        intro x hx y hy eq
        subst y
        have := (h.mem x).mp hx
        have := (mt x).mp hy
        omega
      have p : (s.front ++ tail).Perm rest := by
        apply (List.perm_ext_iff_of_nodup dis nd).mpr
        intro x
        rw [List.mem_append,h.mem,mt,mem]
        omega
      have lens := p.length_eq
      rw [List.length_append] at lens
      have pos : 0 < s.front.length := by
        cases eq : s.front <;> simp_all only [List.isEmpty_nil,not_true_eq_false,
          List.length_cons,Nat.succ_pos]
      have weights : slots a s.front + slots a tail = slots a rest := by
        have eq := sum_perm (p.map fun x => a[x.val].length)
        rw [List.map_append,List.sum_append] at eq
        exact eq
      obtain ⟨next,vc⟩ := advance h m
      have res := ih tail next nt mt (by omega)
      exact ⟨res.1,by rw [res.2,vc]; omega⟩

theorem table (r : Fin q) (m : Metric a d) (zero : ∀ x, d x = 0 ↔ x = r) :
    (∀ x : Fin q, (bfs a r).dist[x.val] = some (d x)) ∧
    (bfs a r).visits = q + slots a (List.finRange q) := by
  let start : Wave q := ⟨(Vector.replicate q none).set r.val (some 0), [r], 0⟩
  have init : AtLevel d 0 start := by
    refine ⟨by simp [start],by simp [start,zero],?_⟩
    intro x
    by_cases e : x = r
    · subst x; simp [start,(zero r).mpr rfl]
    · have ne : r.val ≠ x.val := fun p => e (Fin.ext p.symm)
      simp [start,Vector.getElem_set_ne _ _ ne,zero,e]
  obtain ⟨val,c⟩ := loop_spec m q (List.finRange q) init (List.nodup_finRange q)
    (by simp) (by simp)
  rw [List.length_finRange,show start.visits = 0 from rfl,Nat.zero_add] at c
  exact ⟨val,c⟩

variable {V : Type} {G : Graph V} {t : State V} {r : V}

theorem layout_bfs (b : Layout G t a) (v : Valid G t) (rr : t.R r) :
    let out := bfs a (b.id r)
    BFS G t r (fun x => distance out (b.id x)) ∧
    (∀ j : Fin q, out.dist[j.val] ≠ none) ∧
    out.visits = q + slots a (List.finRange q) := by
  obtain ⟨f,h⟩ := distances_exist v rr
  let d := fun i => f (b.rep i)
  have lift (x : V) (rx : t.R x) : d (b.id x) = f x :=
    h.constant _ _ (b.inside _) rx ((b.same _ _ (b.inside _) rx).mpr (b.sectionID _))
  have zero (i : Fin q) : d i = 0 ↔ i = b.id r := by
    unfold d
    rw [h.zero _ (b.inside i),b.same _ _ (b.inside i) rr,b.sectionID]
  have metric : Metric a d := by
    constructor
    · intro i j e
      obtain ⟨x,y,rx,ry,rfl,rfl,xy⟩ := b.sound i j e
      rw [lift _ rx,lift _ ry]
      exact h.lip x y rx ry xy
    · intro j pos
      obtain ⟨z,y,rz,hz,ry,e,p⟩ := h.pred _ (b.inside j) pos
      have zj : b.id z = j := ((b.same _ _ (b.inside j) rz).mp hz).symm.trans (b.sectionID _)
      have dy : d (b.id y) + 1 = d j := by rw [lift _ ry]; exact p
      have ne : b.id y ≠ b.id z := by
        intro eq
        rw [eq,zj] at dy
        omega
      exact ⟨b.id y,zj ▸ b.visible y z ry rz (G.symm e) ne,dy⟩
  obtain ⟨out,c⟩ := table _ metric zero
  let g := fun x => distance (bfs a (b.id r)) (b.id x)
  have eq (x : V) (rx : t.R x) : g x = f x := by
    simp [g,distance,out,lift _ rx]
  unfold g at eq
  refine ⟨⟨?_,?_,?_,?_⟩,fun j => by simp [out],c⟩
  · intro x rx; rw [eq x rx]; exact h.zero x rx
  · intro x y rx ry e; rw [eq x rx,eq y ry]; exact h.lip x y rx ry e
  · intro x rx pos
    rw [eq x rx] at pos
    obtain ⟨z,y,rz,hz,ry,e,p⟩ := h.pred x rx pos
    exact ⟨z,y,rz,hz,ry,e,by rw [eq y ry,eq x rx]; exact p⟩
  · intro x y rx ry same
    rw [eq x rx,eq y ry]
    exact h.constant x y rx ry same

end CliqueCoverage.Engine
