import Model

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k n m : Nat} {t u w : State V}
  {i j : Nat} {r x y a b : V} {d : V → Nat} {X Y Z : PredV V}

theorem Sub.chain (h : Sub X Y) (g : Sub Y Z) : Sub X Z := fun z hz => g z (h z hz)
theorem subset_self : Sub X X := fun _ h => h
theorem Sub.eq (h : Sub X Y) (g : Sub Y X) : X = Y :=
  funext fun z => propext ⟨h z, g z⟩

-- A path down the recursion, with the same decision for all children of a call.
theorem Down.extend (p : Down G k t u n) (q : Down G k u w m) : Down G k t w (m+n) := by
  induction p with
  | refl => exact q
  | step v can _ ih => exact .step v can (ih q)

theorem descent (g : Generated G k n t) : Down G k (initial V) t n := by
  induction g with
  | start => exact .refl
  | @next n t i a _ _ v can _ _ ih =>
    rw [Nat.add_comm]
    exact ih.extend (.step (i := i) (a := a) v can .refl)

theorem child_in : Sub (child G k t d i a).R t.R :=
  fun z h => (child_sub z h).1

theorem solid_child (bfs : BFS G t r d) : Solid t (child G k t d i a).R := by
  intro x y cx ry s
  have hx := child_sub x cx
  have hy : high t d i y := ⟨ry, (bfs.constant x y hx.1 ry s) ▸ hx.2⟩
  exact ⟨cx.1, .step cx.2 ⟨hx,hy,.inr (.inl s)⟩⟩

theorem Down.inside (p : Down G k t u n) : Sub u.R t.R := by
  induction p with
  | refl => exact subset_self
  | step _ _ _ ih => exact ih.chain child_in

theorem Down.whole (p : Down G k t u n) : Solid t u.R := by
  induction p with
  | refl => exact fun _ _ _ h _ => h
  | step v can q ih =>
    intro x y ux ry s
    have cy := solid_child (k := k) (select G k _ v can).bfs x y (q.inside x ux) ry s
    exact ih x y ux cy (.inl s)

theorem Down.clear (p : Down G k t u n) (h : Clean u) (ux : u.R x) : ¬ t.bad x := by
  induction p with
  | refl => exact h x ux
  | step _ _ q ih =>
    intro bad
    exact ih h ux (.inr ⟨x,q.inside x ux,.inl (State.refl _ x),.inl bad⟩)

theorem Down.external (p : Down G k t u n) (h : Clean u) (ux : u.R x)
    (ry : t.R y) (ny : ¬ u.R y) (e : G.edge x y) : t.real y := by
  induction p with
  | refl => exact False.elim (ny ry)
  | @step t u i a n v can q ih =>
    by_cases cy : (child G k t (select G k t v can).dist i a).R y
    · exact (ih h ux cy ny).1
    · exact Classical.byContradiction fun z => q.clear h ux
        (.inr ⟨x,q.inside x ux,.inl (t.refl x),.inr ⟨y,ry,cy,z,e⟩⟩)

-- Lift connectivity through the quotients. Every saturated connected
-- subset in the child is connected in the parent quotient.
theorem lift_connected
    (le : Sub X (child G k t d i a).R) (solid : Solid (child G k t d i a) X)
    (con : Connected (jump G (child G k t d i a)) X) : Connected (jump G t) X := by
  intro P seed step
  have go : ∀ z w, X z → P z → X w → zone G t d (i+1) z w → P w := by
    intro z w xz pz _ path
    have aux : ∀ l, Walk (InZone G t (high t d (i+1))) z l →
        zone G t d i a l ∧ X l ∧ P l := by
      intro l walk
      induction walk with
      | start => exact ⟨le z xz,xz,pz⟩
      | @step f g prev e ih =>
        have cg : zone G t d i a g := ⟨ih.1.1,.step ih.1.2
          ⟨component_sub f ih.1, ⟨e.2.1.1,Nat.le_of_succ_le e.2.1.2⟩,e.2.2⟩⟩
        have xg := solid z g xz cg (.inr ⟨path.1,.step prev e⟩)
        exact ⟨cg,xg,step f g ih.2.1 ih.2.2 xg e.2.2⟩
    exact (aux w path.2).2.2
  apply con P seed
  intro z w xz pz xw jmp
  rcases jmp with e | (s | p) | (s | p)
  · exact step z w xz pz xw (.inl e)
  · exact step z w xz pz xw (.inr (.inl s))
  · exact go z w xz pz xw p
  · exact step z w xz pz xw (.inr (.inr s))
  · exact go z w xz pz xw ⟨component_sub z p,p.2.back⟩

theorem Down.connected (p : Down G k t u n) (val : Valid G u) :
    Connected (jump G t) u.R := by
  induction p with
  | refl => exact val.conn
  | step v can q ih =>
    exact lift_connected q.inside q.whole (ih val)

theorem region_connected (conn : Connected G.edge (fun _ => True)) (g : Generated G k n t) :
    Connected G.edge t.R := by
  intro P seed step
  apply (descent g).connected (generated_valid conn g) P seed
  intro z w rz pz rw h
  rcases h with e | eq
  · exact step z w rz pz rw e
  · have ee : z = w := eq.elim id Eq.symm
    exact ee ▸ pz

theorem Ordered.flip (o : Ordered G X Y) : Ordered G Y X := by
  rcases o with le | le | ⟨dis,off⟩
  · exact .inr (.inl le)
  · exact .inl le
  · exact .inr (.inr ⟨fun z yz xz => dis z xz yz,
      fun z w yz xw e => off w z xw yz (G.symm e)⟩)

theorem zone_span (le : i ≤ j) (hx : zone G t d j b x) (hy : zone G t d j b y) :
    zone G t d i x y := by
  have lower : Sub (high t d j) (high t d i) :=
    fun z hz => ⟨hz.1,Nat.le_trans le hz.2⟩
  refine ⟨lower x (component_sub x hx),?_⟩
  have p := hx.2.back.append hy.2
  clear hy
  induction p with
  | start => exact .start
  | step _ e ih => exact .step ih ⟨lower _ e.1,lower _ e.2.1,e.2.2⟩

theorem zone_same (hx : zone G t d i a x) (hy : zone G t d i b x) :
    child G k t d i a = child G k t d i b := by
  have eq : zone G t d i a = zone G t d i b := by
    apply Sub.eq
    · exact fun _ h => ⟨hy.1,hy.2.append (hx.2.back.append h.2)⟩
    · exact fun _ h => ⟨hx.1,hx.2.append (hy.2.back.append h.2)⟩
  unfold child skeleton
  rw [eq]

theorem Compatible.flip (o : Compatible G u w) : Compatible G w u := by
  rcases o with le | le | ⟨dis,off⟩
  · exact .inr (.inl le)
  · exact .inl le
  · exact .inr (.inr ⟨fun z yz xz => dis z xz yz,
      fun cw cu z l yz xl e => off cu cw l z xl yz (G.symm e)⟩)

theorem deeper (lt : i < j) (p : Down G k (child G k t d i a) u n)
    (q : Down G k (child G k t d j b) w m) : Compatible G u w := by
  have all : ∀ z, u.R z → w.R z → Sub w.R u.R := by
    intro z uz wz y wy
    have path := zone_span (Nat.le_of_lt lt) (q.inside z wz) (q.inside y wy)
    have cz := p.inside z uz
    exact p.whole z y uz ⟨cz.1,cz.2.append path.2⟩
      (.inr (zone_span lt (q.inside z wz) (q.inside y wy)))
  by_cases meet : Meets u.R w.R
  · obtain ⟨z,uz,wz⟩ := meet
    exact .inr (.inl (all z uz wz))
  have dis : Apart u.R w.R := fun z uz wz => meet ⟨z,uz,wz⟩
  refine .inr (.inr ⟨dis,?_⟩)
  intro h _ z y uz wy e
  have hy := child_sub y (q.inside y wy)
  have cy : (child G k t d i a).R y := component_extend (p.inside z uz)
    ⟨hy.1,Nat.le_trans (Nat.le_of_lt lt) hy.2⟩ e
  have eq := (p.external h uz cy (fun uy => dis y uy wy) e).2
  exact Nat.not_le_of_lt lt (eq ▸ hy.2)

-- The same-index overlap case is the only one requiring recursion.
theorem compare_paths (p : Down G k t u n) (q : Down G k t w m)
    : Compatible G u w := by
  induction p generalizing m with
  | refl => exact .inr (.inl q.inside)
  | @step t u i a n v can p ih =>
    cases q with
    | refl => exact .inl (Down.inside (.step v can p))
    | @step _ w j b m _ _ q =>
      rcases Nat.lt_trichotomy i j with lt | eq | gt
      · exact deeper lt p q
      · subst j
        let d := (select G k t v can).dist
        by_cases common : Meets (zone G t d i a) (zone G t d i b)
        · obtain ⟨z,az,bz⟩ := common
          have eq := zone_same (k := k) az bz
          rw [← eq] at q
          exact ih q
        refine .inr (.inr ⟨fun z uz wz => common ⟨z,p.inside z uz,q.inside z wz⟩,?_⟩)
        intro _ _ z y uz wy e
        exact common ⟨y,component_extend (p.inside z uz)
          (child_sub y (q.inside y wy)) e,q.inside y wy⟩
      · exact (deeper gt q p).flip

theorem laminar (g : Generated G k n u) (f : Generated G k m w) :
    Sub u.R w.R ∨ Sub w.R u.R ∨ Apart u.R w.R :=
  (compare_paths (descent g) (descent f)).imp id (fun h => h.imp id And.left)

theorem clean_laminar (g : Generated G k n u) (f : Generated G k m w)
    (cu : Clean u) (cw : Clean w) : Ordered G u.R w.R :=
  (compare_paths (descent g) (descent f)).imp id
    (fun h => h.imp id (fun z => ⟨z.1,z.2 cu cw⟩))

end CliqueCoverage
