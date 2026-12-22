import Bags

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {x y z : V}
  {A B C D P R S T X Y Z : PredV V}

-- One eligible child is selected at each parent where possible.
theorem policy_valid (G : Graph V) (k : Nat) : Policy G k (policy G k) := by
  constructor
  · rintro P C ⟨h,rfl⟩
    exact Classical.choose_spec h
  · rintro P C D ⟨h,rfl⟩ ⟨_,rfl⟩
    rfl
  · intro P C e
    have h : ∃ D, Eligible G k P D := ⟨C,e⟩
    exact ⟨_,h,rfl⟩

variable {pick : ChoiceRel V}

-- Follow selected links to the deepest retained bag.
theorem ends_exist (pol : Policy G k pick) (P : PredV V) : ∃ D, Ends pick P D := by
  suffices go : ∀ n R, size G R = n → ∃ D, Ends pick R D from go _ P rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro R eq
    by_cases has : ∃ C, pick R C
    · obtain ⟨C,sel⟩ := has
      obtain ⟨D,h⟩ := ih (size G C) (eq ▸ (pol.valid sel).1.lt.lt G) C rfl
      exact ⟨D,.step sel h⟩
    exact ⟨R,.stop fun C s => has ⟨C,s⟩⟩

theorem Ends.unique (pol : Policy G k pick) (h : Ends pick P R) (g : Ends pick P D) :
    R = D := by
  induction h with
  | stop done =>
    cases g with
    | stop => rfl
    | step sel _ => exact False.elim (done _ sel)
  | step sel _ ih =>
    cases g with
    | stop done => exact False.elim (done _ sel)
    | step other tail => exact ih ((pol.unique sel other).symm ▸ tail)

theorem Ends.info (pol : Policy G k pick) (h : Ends pick P D) (p : Node G k P) :
    Retained G k pick D ∧ Sub D P ∧ Sub (Bag G k P) (Bag G k D) := by
  induction h with
  | stop done => exact ⟨⟨p,done⟩,subset_self,subset_self⟩
  | step sel _ ih =>
    have e := pol.valid sel
    obtain ⟨r,le,bag⟩ := ih e.1.low
    exact ⟨r,le.chain e.1.lt.1,fun x bx => bag x (.inr (e.2 x bx))⟩

theorem Link.outside (l : Link G k C P) (b : Bag G k P x) : ¬ C x :=
  b.elim (fun o => o.2 C l.low l.lt) (fun f cx => f.1 (l.lt.1 x cx))

theorem bag_inclusion [Nonempty V] (conn : Connected G.edge (AllV V))
    (p : Node G k P) (d : Node G k D) (le : Sub (Bag G k P) (Bag G k D)) :
    D = P ∨ ∃ C, Eligible G k P C := by
  obtain ⟨x,ox⟩ := own_exists conn p
  have dp := bag_below d p (le x (.inl ox)) ox.1
  by_cases pd : Sub P D
  · exact .inl (dp.eq pd)
  obtain ⟨C,l,dc⟩ := child_above d ⟨dp,pd⟩ p
  exact .inr ⟨C,l,fun z b => (closed_sub dc z (le z b)).resolve_left (l.outside b)⟩

theorem retained_maximal [Nonempty V] (conn : Connected G.edge (AllV V))
    (pol : Policy G k pick) (p : Retained G k pick P) : Atom G k (Bag G k P) := by
  refine ⟨bag_safe conn p.1,?_⟩
  intro B safe le
  obtain ⟨x,ox⟩ := own_exists conn p.1
  obtain ⟨D,d,bd⟩ := safe.in_bag ⟨x,le x (.inl ox)⟩
  rcases bag_inclusion conn p.1 d (le.chain bd) with eq | ⟨_,e⟩
  · exact eq ▸ bd
  · obtain ⟨C,sel⟩ := pol.total e
    exact False.elim (p.2 C sel)

theorem atoms_exact [Nonempty V] (conn : Connected G.edge (AllV V))
    (pol : Policy G k pick) (A : PredV V) : AtomsOut G k pick A ↔ Atom G k A := by
  constructor
  · rintro ⟨P,p,rfl⟩
    exact retained_maximal conn pol p
  · intro atom
    have non : ∃ x, A x := by
      apply Classical.byContradiction
      intro no
      have r := root_node G k
      obtain ⟨x,o⟩ := own_exists conn r
      exact no ⟨x,atom.2 _ (bag_safe conn r)
        (fun z az => False.elim (no ⟨z,az⟩)) x (.inl o)⟩
    obtain ⟨P,p,ap⟩ := atom.1.in_bag non
    obtain ⟨D,h⟩ := ends_exist pol P
    obtain ⟨rd,_,le⟩ := h.info pol p
    have ad := ap.chain le
    exact ⟨D,rd,ad.eq (atom.2 _ (bag_safe conn rd.1) ad)⟩

theorem siblings (l : Link G k C P) (f : Link G k D P) (ne : C ≠ D) :
    Apart C D ∧ ∀ x y, C x → D y → ¬ G.edge x y := by
  rcases l.low.order f.low with cd | dc | off
  · have nd : ¬ Sub D C := fun dc => ne (cd.eq dc)
    exact False.elim (l.gap D f.low ⟨cd,nd⟩ f.lt)
  · have nc : ¬ Sub C D := fun cd => ne (cd.eq dc)
    exact False.elim (f.gap C l.low ⟨dc,nc⟩ l.lt)
  · exact off

-- The upper endpoint can move down a sibling branch, never into C.
theorem upper_outside (pol : Policy G k pick) (l : Link G k C P) (free : ¬ pick P C)
    (h : Ends pick P D) (bx : Bag G k D x) : ¬ C x := by
  cases h with
  | stop => exact l.outside bx
  | @step _ B _ sel tail =>
    have f := (pol.valid sel).1
    have off := siblings l f (fun eq => free (eq.symm ▸ sel))
    have le := (tail.info pol f.low).2.1
    intro cx
    rcases closed_sub le x bx with b | ⟨_,y,by',e⟩
    · exact off.1 x cx b
    · exact off.2 x y cx by' (G.symm e)

theorem reduced_intersection (pol : Policy G k pick) (l : Link G k C P)
    (free : ¬ pick P C) (hc : Ends pick C X) (hp : Ends pick P Y) :
    (fun z => Bag G k X z ∧ Bag G k Y z) = Boundary G C := by
  obtain ⟨_,xc,bx⟩ := hc.info pol l.low
  have by' := (hp.info pol l.high).2.2
  funext z
  apply propext
  exact ⟨fun h => (closed_sub xc z h.1).resolve_left (upper_outside pol l free hp h.2),
    fun f => ⟨bx z (.inr f),by' z (l.lift f)⟩⟩


-- An unselected edge has an upper witness even if the original
-- parent was equal to this separator and chose a different child.
theorem upper_witness [Nonempty V] (conn : Connected G.edge (AllV V))
    (pol : Policy G k pick) (l : Link G k C P) (free : ¬ pick P C)
    (hp : Ends pick P Y) : ∃ y, Bag G k Y y ∧ ¬ Boundary G C y := by
  cases hp with
  | stop done =>
    apply Classical.byContradiction
    intro none
    have sub : Sub (Bag G k P) (Boundary G C) :=
      fun y by' => Classical.byContradiction fun nb => none ⟨y,by',nb⟩
    obtain ⟨D,chosen⟩ := pol.total ⟨l,sub⟩
    exact done D chosen
  | @step _ D _ sel tail =>
    have f := (pol.valid sel).1
    have off := siblings l f (fun eq => free (eq.symm ▸ sel))
    obtain ⟨y,oy⟩ := own_exists conn f.low
    refine ⟨y,(tail.info pol f.low).2.2 y (.inl oy),?_⟩
    rintro ⟨_,z,cz,e⟩
    exact off.2 z y cz oy.1 e

theorem edge_sound [Nonempty V] (conn : Connected G.edge (AllV V))
    (pol : Policy G k pick) (l : Link G k C P) (free : ¬ pick P C) :
    Target G k (Boundary G C) := by
  obtain ⟨Y,hp⟩ := ends_exist pol P
  obtain ⟨x,ox⟩ := own_exists conn l.low
  obtain ⟨y,by',ny⟩ := upper_witness conn pol l free hp
  have nx : ¬ Boundary G C x := fun f => f.1 ox.1
  have out := upper_outside pol l free hp by'
  have s := l.low.small
  refine ⟨s,x,y,nx,ny,fun path => out (stay_inside ox.1 path),?_⟩
  intro T le missing
  have st : Small G k T :=
    ⟨fun a b ta tb => s.1 a b (le a ta) (le b tb),Nat.le_trans (tally_mono le _) s.2⟩
  have rest : ∃ z, Boundary G C z ∧ ¬ T z :=
    Classical.byContradiction fun no => missing fun z f =>
      Classical.byContradiction fun nt => no ⟨z,f,nt⟩
  obtain ⟨z,f,nt⟩ := rest
  have first := bag_safe conn l.low x z (.inl ox) (.inr f) T st (fun t => nx (le x t)) nt
  have hi := hp.info pol l.high
  have last := bag_safe conn hi.1.1 z y (hi.2.2 z (l.lift f)) by' T st nt
    (fun t => ny (le y t))
  exact ⟨first.1,first.2.append last.2⟩

-- If the recorded full component C is contracted, every other full
-- component of its boundary forces a sibling with that same boundary.
theorem alternate_edge [Nonempty V] (conn : Connected G.edge (AllV V))
    (pol : Policy G k pick) (sel : pick P C) (f : Full G (Boundary G C) Y)
    (dis : Apart C Y) :
    ∃ D, Link G k D P ∧ ¬ pick P D ∧ Boundary G D = Boundary G C := by
  obtain ⟨l,eq⟩ := pol.valid sel
  obtain ⟨z,oz⟩ := own_exists conn l.high
  have sz := eq z (.inl oz)
  obtain ⟨y,yy,e⟩ := ((f.boundary z).mpr sz).2
  have nby : ¬ Bag G k P y := fun b => f.away yy (eq y b)
  have py : P y :=
    Classical.byContradiction fun no => nby (.inr ⟨no,z,oz.1,G.symm e⟩)
  have sub : ∃ B, Node G k B ∧ Proper B P ∧ B y := by
    apply Classical.byContradiction
    intro no
    exact nby (.inl ⟨py,fun B b bp by' => no ⟨B,b,bp,by'⟩⟩)
  obtain ⟨B,b,bp,by'⟩ := sub
  obtain ⟨D,d,bd⟩ := child_above b bp l.high
  have dy := bd y by'
  have free : ¬ pick P D := fun other => dis y ((pol.unique other sel) ▸ dy) yy
  have le : Sub (Boundary G D) (Boundary G C) := fun w fw => eq w (d.lift fw)
  have yd : Sub Y D := by
    apply f.connected D ⟨y,yy,dy⟩
    exact fun a w _ da yw edge => Classical.byContradiction fun nw =>
      f.away yw (le w ⟨nw,a,da,edge⟩)
  refine ⟨D,d,free,le.eq ?_⟩
  intro w sw
  obtain ⟨a,ya,edge⟩ := ((f.boundary w).mpr sw).2
  exact ⟨d.outside (l.lift sw),a,yd a ya,edge⟩

theorem recorded_survives [Nonempty V] (conn : Connected G.edge (AllV V))
    (pol : Policy G k pick) (c : Node G k C) (eq : Boundary G C = S)
    (f : Full G S Y) (dis : Apart C Y) : Survives G k pick S := by
  obtain ⟨y,yy⟩ := f.nonempty
  obtain ⟨P,l,_⟩ := parent_of c
    ⟨fun _ _ => trivial,fun le => dis y (le y trivial) yy⟩ (root_node G k)
  by_cases sel : pick P C
  · obtain ⟨D,d,free,h⟩ := alternate_edge conn pol sel (eq.symm ▸ f) dis
    exact ⟨D,P,d,free,h.trans eq⟩
  exact ⟨C,P,l,sel,eq⟩

theorem surviving_exact [Nonempty V] (conn : Connected G.edge (AllV V))
    (pol : Policy G k pick) (S : PredV V) : Survives G k pick S ↔ Target G k S := by
  constructor
  · rintro ⟨C,P,l,free,rfl⟩
    exact edge_sound conn pol l free
  · rintro ⟨s,x,y,m⟩
    obtain ⟨R,r,eq,which⟩ := capture_node conn s m
    have dis : Apart (side G S x) (side G S y) :=
      fun z xz yz => m.cut ⟨m.left,xz.2.append yz.2.back⟩
    rcases which with h | h
    · exact recorded_survives conn pol r eq (side_full m.swap) (h.symm ▸ dis)
    · subst R
      exact recorded_survives conn pol r eq (side_full m) (fun z yz xz => dis z xz yz)

-- Set-valued output from actual intersections after following both chains.
theorem separators_exact [Nonempty V] (conn : Connected G.edge (AllV V))
    (pol : Policy G k pick) (S : PredV V) : SeparatorsOut G k pick S ↔ Target G k S := by
  rw [← surviving_exact conn pol S]
  constructor
  · rintro ⟨C,P,X,Y,l,free,hc,hp,eq⟩
    exact ⟨C,P,l,free,(reduced_intersection pol l free hc hp).symm.trans eq⟩
  · rintro ⟨C,P,l,free,eq⟩
    obtain ⟨X,hc⟩ := ends_exist pol C
    obtain ⟨Y,hp⟩ := ends_exist pol P
    exact ⟨C,P,X,Y,l,free,hc,hp,(reduced_intersection pol l free hc hp).trans eq⟩

theorem exact_outputs [Nonempty V] (conn : Connected G.edge (AllV V)) (k : Nat) :
    SeparatorsOut G k (policy G k) = Target G k ∧
    AtomsOut G k (policy G k) = Atom G k :=
  ⟨funext fun S => propext (separators_exact conn (policy_valid G k) S),
   funext fun A => propext (atoms_exact conn (policy_valid G k) A)⟩

end CliqueCoverage

#print axioms CliqueCoverage.exact_outputs
