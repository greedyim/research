import SearchBound
namespace CliqueCoverage.Engine.Cost
open Desc
set_option autoImplicit false
variable {N : Nat} {G : Graph (Fin N)} {p u : Job G}

theorem owns_iff (x : Fin N) (p : Job G) : owns x p = true ↔ p.state.R x := by
  letI := p.active
  simp [owns]

variable [DecidableRel G.edge] (law : LevelLaw N) (k : Nat)

theorem copies (p : Job G) (x : Fin N) :
    (spawn law k p).countP (owns x) =
      if owns x p then dist k p x else 0 := by
  letI : Nonempty (Fin N) := ⟨x⟩
  let d := dist k p
  let kids := (spawn law k p).filter (owns x)
  let level := fun u : Job G => d (base k p u)
  obtain ⟨r,_,bfs⟩ := law (pack p) p.valid k
  have info (u : Job G) (m : u ∈ kids) :
      Branch G k p.state d u.state (level u) ∧ u.state.R x := by
    obtain ⟨mem,hit⟩ := List.mem_filter.mp m
    obtain ⟨i,h⟩ := (spawned mem).1
    have eq : level u = i := (h.base bfs).2
    exact ⟨eq.symm ▸ h,(owns_iff _ _).mp hit⟩
  have nd : (kids.map level).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ((siblings law k p).filter (owns x))
    intro u v a b diff eq
    obtain ⟨f,ux⟩ := info u a
    obtain ⟨g,vx⟩ := info v b
    have e : level u = level v := eq
    have fv : Branch G k p.state d u.state (level v) := e ▸ f
    exact diff ((fv.from_seed ux).trans (g.from_seed vx).symm)
  let size := if owns x p then d x else 0
  have perm : (kids.map level).Perm (List.range' 1 size) := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_range' 1)).mpr
    intro i
    rw [List.mem_range']
    constructor
    · intro m
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
      obtain ⟨h,ux⟩ := info u mu
      obtain ⟨rx,le⟩ := h.highAt ux
      have pos := h.pos
      have eq : size = d x := ite_eq_left ((owns_iff _ _).mpr rx)
      exact ⟨level u-1,by omega,by omega⟩
    · rintro ⟨a,lt,eq⟩
      have rx : p.state.R x := by
        apply Classical.byContradiction; intro no
        have : size = 0 := ite_eq_right (fun e => no ((owns_iff x p).mp e))
        omega
      have e : size = d x := ite_eq_left ((owns_iff _ _).mpr rx)
      have highx : high p.state d i x := ⟨rx,by omega⟩
      obtain ⟨u,mu,hu⟩ := spawn_covers law k p i x (by omega) highx
      have h : Branch G k p.state d u.state i := ⟨⟨x,highx,hu⟩,by omega⟩
      have ux : u.state.R x := by rw [hu]; exact ⟨highx,.start⟩
      exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨mu,(owns_iff x u).mpr ux⟩,(h.base bfs).2⟩
  rw [List.countP_eq_length_filter]
  simpa only [List.length_map,List.length_range'] using perm.length_eq

omit [DecidableRel G.edge] in
theorem exchange (us : List (Job G)) (es : List (Edge N)) :
    sumOn us (fun u => es.countP fun e => owns e.1 u) =
      sumOn es (fun e => us.countP (owns e.1)) := by
  induction es with
  | nil =>
    unfold sumOn
    induction us with
    | nil => rfl
    | cons u us ih => simp_all
  | cons e es ih =>
    unfold sumOn at ih ⊢
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction us with
    | nil => rfl
    | cons u us ind =>
      simp only [List.map_cons,List.sum_cons]
      rw [ind,List.countP_cons,List.countP_cons]
      omega

theorem duplication (p : Job G) :
    sumOn (spawn law k p) localSize =
    sumOn (allRows p.table) (fun e => if owns e.1 p then dist k p e.1 else 0) := by
  have eq : (spawn law k p).map localSize = (spawn law k p).map
      (fun u => (allRows p.table).countP fun e => owns e.1 u) := by
    apply List.map_congr_left
    intro u m
    letI := u.active
    obtain ⟨_,table,ready⟩ := spawned m
    unfold localSize
    rw [rows_eq ready,table,List.countP_eq_length_filter]; rfl
  unfold sumOn
  rw [eq]
  exact (exchange _ _).trans (by simp only [sumOn,copies])

-- Removing the two arcs of the last step of a descending BFS path
-- leaves all lower steps available, even in the presence of contractions.
omit [DecidableRel G.edge] in
theorem square {r : Fin N} {d : Fin N → Nat} (bfs : BFS G p.state r d)
    (x : Fin N) (rx : p.state.R x) :
    d x * d x ≤ sumOn (allRows p.table) (fun e => if owns e.1 p then d e.1 else 0) := by
  let w := fun e : Edge N => if owns e.1 p then d e.1 else 0
  suffices ∀ n, ∀ y, p.state.R y → d y = n → ∀ es : List (Edge N),
      (∀ a b, d a ≤ n → d b ≤ n → G.edge a b → (a,b) ∈ es) →
      n*n ≤ sumOn es w from this _ x rx rfl _ (fun _ _ _ _ e => (rows_mem p.table _ _).mpr e)
  intro n
  induction n with
  | zero => intros; exact Nat.zero_le _
  | succ n ih =>
    intro y ry dy es covers
    obtain ⟨z,b,rz,rel,rb,e,step⟩ := bfs.pred y ry (by omega)
    have dz := bfs.constant _ _ ry rz rel
    have nez : z ≠ b := by intro eq; rw [eq] at dz; omega
    have first := covers z b (by omega) (by omega) e
    have sec : (b,z) ∈ es.erase (z,b) :=
      (List.mem_erase_of_ne (fun eq => nez (congrArg Prod.snd eq))).mpr
        (covers b z (by omega) (by omega) (G.symm e))
    let rest := (es.erase (z,b)).erase (b,z)
    have smaller : n*n ≤ sumOn rest w := by
      apply ih b rb (by omega)
      intro u v hu hv edge
      have a : (u,v) ≠ (b,z) := by
        intro eq; have h : v = z := congrArg Prod.snd eq; rw [h] at hv; omega
      have l : (u,v) ≠ (z,b) := by
        intro eq; have h : u = z := congrArg Prod.fst eq; rw [h] at hu; omega
      exact (List.mem_erase_of_ne a).mpr ((List.mem_erase_of_ne l).mpr
        (covers u v (by omega) (by omega) edge))
    have perm : es.Perm ((z,b)::(b,z)::rest) :=
      (List.perm_cons_erase first).trans (List.Perm.cons _ (List.perm_cons_erase sec))
    have wz : w (z,b) = d z := ite_eq_left ((owns_iff z p).mpr rz)
    have wb : w (b,z) = d b := ite_eq_left ((owns_iff b p).mpr rb)
    unfold sumOn at smaller ⊢
    rw [sum_perm (perm.map w),List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      wz,wb,Nat.succ_mul,Nat.mul_succ]
    omega

theorem child_lower (p : Job G) (x : Fin N) (rx : p.state.R x) :
    dist k p x * dist k p x ≤ sumOn (spawn law k p) localSize := by
  obtain ⟨_,_,bfs⟩ := law (pack p) p.valid k
  rw [duplication]
  exact square bfs x rx

-- A path in numerical order forces quadratic local lists at depth one.
-- The argument allows any legal root, including a central one.
omit [DecidableRel G.edge] in
theorem path_distance (path : ∀ x y : Fin N, G.edge x y → x.val ≤ y.val + 1)
    {r : Fin N} {d : Fin N → Nat} (bfs : BFS G (initial _) r d) (x : Fin N) :
    x.val ≤ r.val + d x ∧ r.val ≤ x.val + d x := by
  suffices ∀ n, ∀ y, d y = n → y.val ≤ r.val + n ∧ r.val ≤ y.val + n from this _ x rfl
  intro n
  induction n with
  | zero =>
    intro y dy
    have e : y = r := (bfs.zero y trivial).mp dy
    subst y; omega
  | succ n ih =>
    intro y dy
    obtain ⟨z,w,_,yz,_,e,dw⟩ := bfs.pred y trivial (by omega)
    have eq : y = z := yz
    subst z
    have b := ih w (by omega)
    have a := path _ _ e
    have c := path _ _ (G.symm e)
    omega

theorem path_load (conn : Connected G.edge (fun _ => True)) (s : Fin N)
    (path : ∀ x y : Fin N, G.edge x y → x.val ≤ y.val + 1) :
    (N-1)*(N-1) ≤ 4 * sumOn (jobs law k conn s 1) localSize := by
  let p := start conn s
  let d := dist k p
  obtain ⟨r,_,h⟩ := law (pack p) p.valid k
  have bfs : BFS G (initial _) r d := h
  have pos := s.isLt
  let lo : Fin N := ⟨0,by omega⟩
  let hi : Fin N := ⟨N-1,by omega⟩
  have a := (path_distance path bfs lo).2
  have b := (path_distance path bfs hi).1
  have far : ∃ x, N-1 ≤ 2*d x := by
    simp only [lo,hi] at a b
    by_cases side : N-1 ≤ 2*d ⟨0,by omega⟩
    · exact ⟨lo,side⟩
    · exact ⟨hi,by unfold hi; omega⟩
  obtain ⟨x,e⟩ := far
  have m := Nat.mul_le_mul e e
  rw [Nat.mul_mul_mul_comm] at m
  have lower := child_lower law k p x (show (initial (Fin N)).R x from trivial)
  have eq : jobs law k conn s 1 = spawn law k p := by
    change [p].flatMap (spawn law k) = _
    simp
  rw [eq]
  exact Nat.le_trans m (Nat.mul_le_mul_left 4 lower)

theorem path_upper (conn : Connected G.edge (fun _ => True)) (s : Fin N)
    (path : ∀ x y : Fin N, G.edge x y → x.val ≤ y.val + 1) :
    sumOn (jobs law k conn s 1) localSize ≤ (N-1) * (2*N) := by
  have bound : inputSize G ≤ 2*N := by
    unfold inputSize allRows
    rw [List.length_flatMap]
    have size := packing (List.finRange N) Eq G.nodup
      (fun x _ => ⟨x,List.mem_finRange x,rfl⟩)
      (fun _ _ _ ne x y => ne (x.trans y.symm))
    rw [List.length_finRange] at size
    apply Nat.le_trans _ (show G.vertices.length * 2 ≤ 2*N by omega)
    apply sum_const
    intro x _
    rw [List.length_map]
    have nodup : ((sources G).out[x.val]).Nodup := by
      simp only [sources,Vector.getElem_ofFn,Fin.eta]
      exact List.Pairwise.filter _ G.nodup
    apply packing [x.val-1,x.val+1] (fun y z => y.val = z) nodup
    · intro y m
      have e := ((sources G).mem x y).mp m
      have a := path _ _ e
      have b := path _ _ (G.symm e)
      have diff : x.val ≠ y.val := fun eq => G.simple x ((Fin.ext eq).symm ▸ e)
      exact ⟨y.val,by simp; omega,rfl⟩
    · exact fun x y _ ne u v => ne (Fin.ext (u.trans v.symm))
  exact Nat.le_trans (row_cap law k conn s 1)
    (Nat.mul_le_mul ((layer_jobs law k conn s 1).2.2 (by omega)) bound)

end CliqueCoverage.Engine.Cost
