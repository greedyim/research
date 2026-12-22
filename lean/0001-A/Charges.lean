import Regions

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {x y z : V}
  {A B C D P R S T X Y Z : PredV V}

variable {t u w : State V} {a b r o : V} {i j n : Nat} {d : V → Nat}

-- The floor of a zone is a fixed representative on its lowest layer.
-- Choice is made on the set, independent of the seed vertex.
variable [Nonempty V]

theorem floor_spec (bfs : BFS G t r d) (h : high t d i a) :
    let z := floorV G d (zone G t d i a)
    zone G t d i a z ∧ d z = i := by
  let Z := zone G t d i a
  have non : ∃ x, Z x := ⟨a,h,.start⟩
  have spec : Z (floorV G d Z) ∧ ∀ w, Z w → d (floorV G d Z) ≤ d w := by
    unfold floorV
    rw [dite_eq_left non]
    exact Classical.choose_spec (minimum Z d non)
  let z := floorV G d Z
  have hz : Z z := spec.1
  refine ⟨hz,?_⟩
  have highz := component_sub z hz
  have le : i ≤ d z := highz.2
  change d z = i
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,v,ru,s,rv,e,eq⟩ := bfs.pred z highz.1 (by omega)
  have cu : Z u := ⟨h,.step hz.2
    ⟨highz,⟨ru,bfs.constant z u highz.1 ru s ▸ le⟩,.inr (.inl s)⟩⟩
  have cv : Z v := component_extend cu ⟨rv,by omega⟩ e
  have bad : d z ≤ d v := spec.2 v cv
  omega

-- One transition, with one distinguished floor block per resulting call.
omit [Nonempty V] in
theorem Branch.highAt (h : Branch G k t d u i) (ux : u.R x) : high t d i x := by
  obtain ⟨a,_,rfl⟩ := h.made
  exact child_sub x ux

theorem Branch.base (h : Branch G k t d u i) (bfs : BFS G t r d) :
    u.R (floorV G d u.R) ∧ d (floorV G d u.R) = i := by
  obtain ⟨a,ha,rfl⟩ := h.made
  exact floor_spec bfs ha

omit [Nonempty V] in
theorem Branch.from_seed (h : Branch G k t d u i) (ux : u.R x) :
    u = child G k t d i x := by
  obtain ⟨a,_,rfl⟩ := h.made
  exact zone_same ux ⟨child_sub x ux,.start⟩

omit [Nonempty V] in
theorem Branch.rebase (h : Branch G k t d u i) (bfs : BFS G t r d)
    (ux : u.R x) (hy : t.R y) (s : t.same x y) : u.R y := by
  obtain ⟨a,_,rfl⟩ := h.made
  exact solid_child bfs x y ux hy s

omit [Nonempty V] in
theorem Branch.merge (h : Branch G k t d u i) :
    u.same x y ↔ merged G t d i x y := by
  obtain ⟨a,_,rfl⟩ := h.made
  exact Iff.rfl

-- 'Raw' bills an ordinary layer block to itself. A deeper block is
-- billed to the floor of its component at level i+1.
theorem raw_exists (h : Branch G k t d u i) (ux : u.R x)
    (other : ¬ u.same x (floorV G d u.R)) : ∃ z, Raw G t d u i x z := by
  have hx := h.highAt ux
  by_cases eq : d x = i
  · exact ⟨_,.own eq other⟩
  · exact ⟨_,.deep ⟨hx.1,Nat.lt_of_le_of_ne hx.2 (Ne.symm eq)⟩⟩

theorem raw_info (h : Branch G k t d u i) (bfs : BFS G t r d)
    (ux : u.R x) (bill : Raw G t d u i x z) :
    u.R z ∧ u.same x z ∧ t.R z ∧ ¬ t.same z r := by
  have get : ∀ v, u.R v → t.R v ∧ ¬ t.same v r := by
    intro v uv
    have hv := h.highAt uv
    exact ⟨hv.1,fun s => Nat.ne_of_gt (Nat.lt_of_lt_of_le h.pos hv.2)
      ((bfs.zero v hv.1).mpr s)⟩
  cases bill with
  | own => exact ⟨ux,u.refl x,get x ux⟩
  | deep hx =>
    have spec := (floor_spec bfs hx).1
    obtain ⟨a,_,eq⟩ := h.made
    subst u
    have path := zone_span (Nat.le_succ i)
      (show zone G t d (i+1) x x from ⟨hx,.start⟩) spec
    have cz : (child G k t d i a).R (floorV G d (zone G t d (i+1) x)) :=
      ⟨ux.1,ux.2.append path.2⟩
    exact ⟨cz,.inr spec,get _ cz⟩

-- A deep charge cannot coincide with an ordinary one: the former
-- uses precisely the distinguished block omitted by the latter.
theorem no_collision (bfs : BFS G t r d) (f : Branch G k t d w j)
    (wy : w.R y) (hx : high t d (i+1) x)
    (eq : d y = j) (other : ¬ w.same y (floorV G d w.R))
    (s : t.same y (floorV G d (zone G t d (i+1) x))) : False := by
  obtain ⟨cz,dz⟩ := floor_spec bfs hx
  have rz := (component_sub _ cz).1
  have dist := bfs.constant _ _ (f.highAt wy).1 rz s
  have ji := eq.symm.trans (dist.trans dz)
  clear eq
  subst j
  have wz := f.rebase bfs wy rz s
  have state : w = child G k t d (i+1) x := by
    obtain ⟨a,_,e⟩ := f.made
    subst w
    exact zone_same wz cz
  apply other
  have old : t.same y (floorV G d w.R) := by rw [state]; exact s
  exact (f.merge (x := y) (y := floorV G d w.R)).mpr (.inl old)

theorem raw_injective {v : V} (val : Valid G t) (bfs : BFS G t r d)
    (h : Branch G k t d u i) (f : Branch G k t d w j)
    (ux : u.R x) (wy : w.R y)
    (p : Raw G t d u i x z) (q : Raw G t d w j y v) (s : t.same z v) :
    u = w ∧ u.same x y := by
  obtain ⟨uz,xz,rz,_⟩ := raw_info h bfs ux p
  obtain ⟨wv,yv,rv,_⟩ := raw_info f bfs wy q
  have dist := bfs.constant _ _ rz rv s
  have ij : i = j := by
    cases p with
    | own dx ox =>
      cases q with
      | own dy => exact dx.symm.trans (dist.trans dy)
      | deep hy => exact False.elim (no_collision bfs h ux hy dx ox s)
    | deep hx =>
      cases q with
      | own dy oy => exact False.elim (no_collision bfs f wy hx dy oy (val.sym rz rv s))
      | deep hy =>
        exact Nat.succ.inj ((floor_spec bfs hx).2.symm.trans (dist.trans (floor_spec bfs hy).2))
  subst j
  have uv := h.rebase bfs uz rv s
  have eq := (h.from_seed uv).trans (f.from_seed wv).symm
  subst w
  have vu : Valid G u := by
    rw [h.from_seed ux]
    exact valid_child val bfs
  have zv := (h.merge (x := z) (y := v)).mpr (.inl s)
  exact ⟨rfl,vu.trans ux uv wy (vu.trans ux uz uv xz zv) (vu.sym wy uv yv)⟩


-- Reassign the one omitted block at a parent: its distinguished
-- floor need not coincide with the root used by the next BFS.
omit [Nonempty V] in
theorem shift_ok (val : Valid G t) (ro : t.R o) (rr : t.R r)
    (rx : t.R x) (nx : ¬ t.same x r) :
    t.R (shift t o r x) ∧ ¬ t.same (shift t o r x) o := by
  unfold shift
  split
  · rename_i h
    exact ⟨rr,fun s => nx (val.trans rx ro rr h (val.sym rr ro s))⟩
  · rename_i h
    exact ⟨rx,h⟩

omit [Nonempty V] in
theorem shift_inj (val : Valid G t) (ro : t.R o) (rr : t.R r)
    (rx : t.R x) (nx : ¬ t.same x r) (ry : t.R y) (ny : ¬ t.same y r)
    (s : t.same (shift t o r x) (shift t o r y)) : t.same x y := by
  unfold shift at s
  split at s <;> split at s
  · rename_i xo yo
    exact val.trans rx ro ry xo (val.sym ry ro yo)
  · exact False.elim (ny (val.sym rr ry s))
  · exact False.elim (nx s)
  · exact s

-- Paths retain the whole history. Calling the same state via two
-- different paths counts twice. Different seeds of one zone count once.
variable {start : V} {p q : History V}

theorem Route.generated (h : Route G k start n p t o) : Generated G k n t := by
  induction h with
  | root => exact .start
  | step _ lt v can f ih =>
    obtain ⟨a,ha,rfl⟩ := f.made
    exact .next ih lt v can f.pos ha

theorem routes_cover (g : Generated G k n t) (start : V) :
    ∃ p o, Route G k start n p t o := by
  induction g with
  | start => exact ⟨_,_,.root⟩
  | @next n t i a _ lt v can pos seed ih =>
    obtain ⟨p,o,h⟩ := ih
    exact ⟨_,_,.step h lt v can (i := i) ⟨⟨a,seed,rfl⟩,pos⟩⟩

theorem Route.base (h : Route G k start n p t o) : t.R o := by
  cases h with
  | root => exact trivial
  | step _ _ v can f => exact (f.base (select G k _ v can).bfs).1

theorem Route.depth (h : Route G k start n p t o) : n ≤ k := by
  cases h with
  | root => exact Nat.zero_le _
  | step _ lt _ _ _ => exact lt

-- Recursive receipts for all but the distinguished block of a call.
theorem pay_exists (h : Route G k start n p t o) (rx : t.R x) (nx : ¬ t.same x o) :
    ∃ a, Paid G k start n p t o x a := by
  induction h generalizing x with
  | root => exact ⟨_,.root nx⟩
  | step prev lt v can f ih =>
    obtain ⟨z,bill⟩ := raw_exists f rx nx
    let dec := select G k _ v can
    obtain ⟨_,_,rz,nz⟩ := raw_info f dec.bfs rx bill
    obtain ⟨rs,ns⟩ := shift_ok v prev.base dec.pick.1 rz nz
    obtain ⟨a,pay⟩ := ih rs ns
    exact ⟨a,.step prev lt v can f rx bill pay⟩

theorem Paid.nonroot (h : Paid G k start n p t o x z) : z ≠ start := by
  induction h with
  | root ne => exact ne
  | step _ _ _ _ _ _ _ _ ih => exact ih

theorem paid_unique (h : Paid G k start n p t o x z) (g : Paid G k start n q u b y z) :
    p = q ∧ t = u ∧ o = b ∧ t.same x y := by
  induction h generalizing q u b y with
  | root =>
    cases g
    exact ⟨rfl,rfl,rfl,rfl⟩
  | @step n p t o w i x z a prev _ v can f wx bill _ ih =>
    cases g with
    | @step _ q t' o' u j _ z' _ _ _ _ _ f' uy bill' pay' =>
      obtain ⟨rfl,rfl,rfl,s⟩ := ih pay'
      let dec := select G k t v can
      obtain ⟨_,_,rz,nz⟩ := raw_info f dec.bfs wx bill
      obtain ⟨_,_,rz',nz'⟩ := raw_info f' dec.bfs uy bill'
      have eq := shift_inj v prev.base dec.pick.1 rz nz rz' nz' s
      obtain ⟨rfl,same⟩ := raw_injective v dec.bfs f f' wx uy bill bill' eq
      exact ⟨rfl,rfl,rfl,same⟩


-- A separate budget pays for one base block in each noninitial call.
theorem call_exists (h : Route G k start (n+1) p u b) :
    ∃ a, CallPaid G k start n p u b a := by
  cases h with
  | @step _ q t o _ i prev _ v can f =>
    let dec := select G k t v can
    obtain ⟨ub,dist⟩ := f.base dec.bfs
    have rb := (f.highAt ub).1
    have nz := Nat.ne_of_gt (dist.symm ▸ f.pos : 0 < dec.dist (floorV G dec.dist u.R))
    obtain ⟨rs,ns⟩ := shift_ok v prev.base dec.pick.1 rb
      (fun s => nz ((dec.bfs.zero _ rb).mpr s))
    obtain ⟨a,pay⟩ := pay_exists prev rs ns
    exact ⟨a,q,t,o,i,v,can,rfl,prev,f,rfl,pay⟩

theorem CallPaid.nonroot (h : CallPaid G k start n p u b z) : z ≠ start := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pay⟩ := h
  exact pay.nonroot

theorem call_unique (h : CallPaid G k start n p u b z)
    (g : CallPaid G k start n q w a z) : p = q ∧ u = w ∧ b = a := by
  obtain ⟨p',t,o,i,v,can,rfl,prev,f,rfl,pay⟩ := h
  obtain ⟨q',t',o',j,v',can',rfl,_,f',rfl,pay'⟩ := g
  obtain ⟨rfl,rfl,rfl,s⟩ := paid_unique pay pay'
  let dec := select G k t v can
  obtain ⟨ub,di⟩ := f.base dec.bfs
  obtain ⟨wa,dj⟩ := f'.base dec.bfs
  have rb := (f.highAt ub).1
  have ra := (f'.highAt wa).1
  have same := shift_inj v prev.base dec.pick.1 rb
    (fun e => Nat.ne_of_gt f.pos (di.symm.trans ((dec.bfs.zero _ rb).mpr e))) ra
    (fun e => Nat.ne_of_gt f'.pos (dj.symm.trans ((dec.bfs.zero _ ra).mpr e))) s
  have ij := di.symm.trans ((dec.bfs.constant _ _ rb ra same).trans dj)
  clear dj
  subst j
  have ua := f.rebase dec.bfs ub ra same
  have eq := (f.from_seed ua).trans (f'.from_seed wa).symm
  subst w
  exact ⟨rfl,rfl,rfl⟩

-- Original endpoint pairs distinguish parallel edges in any quotient.
omit [Nonempty V] in
theorem edge_level (f : Branch G k t d u i) (e : LiveEdge G u x y) :
    LiveEdge G t x y ∧ i = min (d x) (d y) := by
  obtain ⟨edge,ux,uy,ns⟩ := e
  have hx := f.highAt ux
  have hy := f.highAt uy
  have no : ¬ merged G t d i x y := fun s => ns (f.merge.mpr s)
  refine ⟨⟨edge,hx.1,hy.1,fun s => no (.inl s)⟩,?_⟩
  have lx := hx.2
  have ly := hy.2
  apply Classical.byContradiction
  intro ne
  have ax : high t d (i+1) x := ⟨hx.1,by omega⟩
  have ay : high t d (i+1) y := ⟨hy.1,by omega⟩
  exact no (.inr ⟨ax,.step .start ⟨ax,ay,.inl edge⟩⟩)

theorem edge_unique (h : Route G k start n p u a) (g : Route G k start n q w b)
    (e : LiveEdge G u x y) (e' : LiveEdge G w x y) : p = q ∧ u = w ∧ a = b := by
  induction h generalizing q w b with
  | root =>
    cases g
    exact ⟨rfl,rfl,rfl⟩
  | @step n p t o u i prev _ v can f ih =>
    cases g with
    | @step _ q t' o' _ j prev' _ _ _ f' =>
      obtain ⟨par,di⟩ := edge_level f e
      obtain ⟨par',dj⟩ := edge_level f' e'
      obtain ⟨rfl,rfl,rfl⟩ := ih prev' par par'
      have ij := di.trans dj.symm
      clear dj
      subst j
      have eq := (f.from_seed e.2.1).trans (f'.from_seed e'.2.1).symm
      subst w
      exact ⟨rfl,rfl,rfl⟩

end CliqueCoverage
