import Regions

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {x y z : V}
  {A B C D P R S T X Y Z : PredV V}

theorem Proper.lt (h : Proper X Y) (G : Graph V) : size G X < size G Y := by
  obtain ⟨v,f⟩ := Classical.not_forall.mp h.2
  exact strictly h.1 (Classical.byContradiction fun z => f fun q => False.elim (z q))
    (fun xv => f fun _ => xv)

theorem Proper.thenSub (h : Proper X Y) (g : Sub Y Z) : Proper X Z :=
  ⟨h.1.chain g,fun e => h.2 (g.chain e)⟩
theorem Sub.thenProper (h : Sub X Y) (g : Proper Y Z) : Proper X Z :=
  ⟨h.chain g.1,fun e => g.2 (e.chain h)⟩

-- Distinct recorded regions that pass the clique test.
-- The root is included even when its boundary is empty.
theorem root_node (G : Graph V) (k : Nat) : Node G k (AllV V) := by
  refine ⟨0,initial V,.start,rfl,fun _ _ h => h,⟨?_,?_⟩,.inl rfl⟩
  · exact fun _ _ h => False.elim (h.1 trivial)
  · have eq : Boundary G (AllV V) = fun _ => False :=
      funext fun _ => propext ⟨fun h => h.1 trivial,False.elim⟩
    rw [eq]
    simp [size,tally]

theorem Node.small (h : Node G k R) : Small G k (Boundary G R) := by
  obtain ⟨_,_,_,_,_,s,_⟩ := h
  exact s

theorem Node.connected (h : Node G k R) (conn : Connected G.edge (AllV V)) :
    Connected G.edge R := by
  obtain ⟨_,_,g,rfl,_⟩ := h
  exact region_connected conn g

theorem Node.nonempty [Nonempty V] (h : Node G k R) : ∃ x, R x := by
  obtain ⟨_,_,g,rfl,_⟩ := h
  cases g with
  | start => exact ⟨Classical.choice (inferInstance : Nonempty V),trivial⟩
  | @next _ _ _ a _ _ _ _ _ seed => exact ⟨a,seed,.start⟩

theorem Node.order (h : Node G k X) (g : Node G k Y) : Ordered G X Y := by
  obtain ⟨_,_,p,rfl,cu,_⟩ := h
  obtain ⟨_,_,q,rfl,cw,_⟩ := g
  exact clean_laminar p q cu cw

theorem Node.nested (h : Node G k X) (g : Node G k Y) (m : Meets X Y) :
    Sub X Y ∨ Sub Y X := by
  obtain ⟨v,hx,hy⟩ := m
  exact (h.order g).imp id (fun d => d.resolve_right (fun a => a.1 v hx hy))

theorem nonempty_cut (conn : Connected G.edge (AllV V)) (m : PairMinimal G S x y) :
    ∃ s, S s := by
  apply Classical.byContradiction
  intro empty
  exact m.cut (conn (side G S x) ⟨x,trivial,m.left,.start⟩
    (fun _ b _ h _ e => component_extend h (fun sb => empty ⟨b,sb⟩) e) y trivial)

theorem capture_node (conn : Connected G.edge (AllV V)) (s : Small G k S)
    (m : PairMinimal G S x y) :
    ∃ R, Node G k R ∧ Boundary G R = S ∧ (R = side G S x ∨ R = side G S y) := by
  obtain ⟨n,t,g,_,which,clean,eq,pos,_⟩ :=
    captures_labels conn s.1 (nonempty_cut conn m) s.2 m
  rw [union_boundary] at eq pos
  exact ⟨t.R,⟨n,t,g,rfl,clean,eq.symm ▸ s,.inr pos⟩,eq,which⟩

-- Owners are minimal containing regions. Removing every proper subregion
-- has the same effect as removing their inclusion-maximal members.
theorem parent_of (c : Node G k C) (lt : Proper C R) (r : Node G k R) :
    ∃ P, Link G k C P ∧ Sub P R := by
  obtain ⟨p,⟨np,cp,pr⟩,best⟩ := minimum
    (fun B => Node G k B ∧ Proper C B ∧ Sub B R) (size G) ⟨R,r,lt,subset_self⟩
  exact ⟨p,⟨c,np,cp,fun D nd cd dp => Nat.not_le_of_lt (dp.lt G)
    (best D ⟨nd,cd,dp.1.chain pr⟩)⟩,pr⟩

theorem child_above (c : Node G k C) (lt : Proper C R) (r : Node G k R) :
    ∃ P, Link G k P R ∧ Sub C P := by
  obtain ⟨p,⟨np,cp,pr⟩,best⟩ := minimum
    (fun B => Node G k B ∧ Sub C B ∧ Proper B R)
    (fun B => G.vertices.length - size G B) ⟨C,c,subset_self,lt⟩
  refine ⟨p,⟨np,r,pr,?_⟩,cp⟩
  intro D nd pd dr
  have a := best D ⟨nd,cp.chain pd.1,dr⟩
  have b := pd.lt G
  have d := size_bound G D
  omega

theorem Link.unique [Nonempty V] (l : Link G k C P) (h : Link G k C R) : P = R := by
  obtain ⟨v,cv⟩ := l.low.nonempty
  rcases l.high.nested h.high ⟨v,l.lt.1 v cv,h.lt.1 v cv⟩ with pr | rp
  · exact pr.eq (Classical.byContradiction fun no => h.gap P l.high l.lt ⟨pr,no⟩)
  · exact Sub.eq (Classical.byContradiction fun no => l.gap R h.high h.lt ⟨rp,no⟩) rp

theorem Link.lift (l : Link G k C P) (b : Boundary G C x) :
    Bag G k P x := by
  by_cases px : P x
  · refine .inl ⟨px,?_⟩
    intro D nd dp dx
    rcases l.low.order nd with cd | dc | off
    · exact l.gap D nd ⟨cd,fun dc => b.1 (dc x dx)⟩ dp
    · exact b.1 (dc x dx)
    · obtain ⟨z,cz,e⟩ := b.2
      exact off.2 z x cz dx e
  · obtain ⟨z,cz,e⟩ := b.2
    exact .inr ⟨px,z,l.lt.1 z cz,e⟩

theorem Link.intersection (l : Link G k C P) :
    (fun x => Bag G k C x ∧ Bag G k P x) = Boundary G C := by
  funext v
  apply propext
  refine ⟨?_,fun b => ⟨.inr b,l.lift b⟩⟩
  rintro ⟨oc | bc,op | bp⟩
  · exact False.elim (op.2 C l.low l.lt oc.1)
  · exact False.elim (bp.1 (l.lt.1 v oc.1))
  · exact bc
  · exact bc

theorem own_exists [Nonempty V] (conn : Connected G.edge (AllV V)) (r : Node G k R) :
    ∃ x, Own G k R x := by
  obtain ⟨x,rx⟩ := r.nonempty
  by_cases o : Own G k R x
  · exact ⟨x,o⟩
  have get : ∃ C, Node G k C ∧ Proper C R ∧ C x :=
    Classical.byContradiction fun no => o ⟨rx,fun C c cr cx => no ⟨C,c,cr,cx⟩⟩
  obtain ⟨C,c,cr,cx⟩ := get
  obtain ⟨D,l,cd⟩ := child_above c cr r
  have exit : ∃ y, R y ∧ Boundary G D y := by
    apply Classical.byContradiction
    intro no
    apply l.lt.2
    apply r.connected conn D ⟨x,rx,cd x cx⟩
    exact fun a b _ da rb e => Classical.byContradiction fun nb => no ⟨b,rb,nb,a,da,e⟩
  obtain ⟨y,ry,by'⟩ := exit
  exact ⟨y,(l.lift by').resolve_right fun z => z.1 ry⟩


-- A bag meeting a node lies entirely on its closed side.
theorem closed_sub (le : Sub D R) : Sub (Bag G k D) (ClosedSide G R) := by
  intro v b
  rcases b with o | f
  · exact .inl (le v o.1)
  · obtain ⟨z,dz,e⟩ := f.2
    exact Classical.or_iff_not_imp_left.mpr fun nv => ⟨nv,z,le z dz,e⟩

theorem bag_below (d : Node G k D) (r : Node G k R) (b : Bag G k D x) (rx : R x) :
    Sub D R := by
  rcases d.order r with le | le | off
  · exact le
  · apply Classical.byContradiction
    intro no
    exact b.elim (fun o => o.2 R r ⟨le,no⟩ rx) (fun f => f.1 (le x rx))
  · rcases b with o | f
    · exact False.elim (off.1 x o.1 rx)
    · obtain ⟨z,dz,e⟩ := f.2
      exact False.elim (off.2 z x dz rx e)

theorem shrink_cut (s : Small G k S) (nx : ¬ S x) (ny : ¬ S y)
    (cut : ¬ side G S x y) : ∃ T, Small G k T ∧ PairMinimal G T x y := by
  obtain ⟨T,⟨le,no⟩,best⟩ :=
    minimum (fun U => Sub U S ∧ ¬ side G U x y) (size G) ⟨S,subset_self,cut⟩
  refine ⟨T,⟨fun a b ta tb => s.1 a b (le a ta) (le b tb),
    Nat.le_trans (tally_mono le _) s.2⟩,
    fun tx => nx (le x tx),fun ty => ny (le y ty),no,?_⟩
  intro U ut nt
  exact Classical.byContradiction fun f =>
    Nat.not_le_of_lt (Proper.lt ⟨ut,nt⟩ G) (best U ⟨ut.chain le,f⟩)

theorem bag_safe (conn : Connected G.edge (AllV V)) (d : Node G k D) :
    Safe G k (Bag G k D) := by
  intro a b ba bb S s na nb
  apply Classical.byContradiction
  intro cut
  obtain ⟨T,st,m⟩ := shrink_cut s na nb cut
  obtain ⟨R,r,eq,h⟩ := capture_node conn st m
  rcases h with left | right
  · have ra : R a := left.symm ▸ (show side G T a a from ⟨m.left,.start⟩)
    have out := closed_sub (bag_below d r ba ra) b bb
    exact m.cut (left ▸ out.resolve_right fun f => m.right (eq ▸ f))
  · have rb : R b := right.symm ▸ (show side G T b b from ⟨m.right,.start⟩)
    have out := closed_sub (bag_below d r bb rb) a ba
    exact m.swap.cut (right ▸ out.resolve_right fun f => m.left (eq ▸ f))

theorem stay_inside (rx : R x) (path : side G (Boundary G R) x y) : R y := by
  apply side_connected G (Boundary G R) x R ⟨x,⟨path.1,.start⟩,rx⟩ _ y path
  intro z w _ rz zw e
  exact Classical.byContradiction fun nw => component_sub w zw ⟨nw,z,rz,e⟩

theorem Safe.closed (s : Safe G k A) (r : Node G k R) (ax : A x) (rx : R x) :
    Sub A (ClosedSide G R) := by
  intro v av
  by_cases f : Boundary G R v
  · exact .inr f
  exact .inl (stay_inside rx (s x v ax av _ r.small (fun a => a.1 rx) f))

-- Direct replacement for subtree Helly: choose a smallest region meeting A.
theorem Safe.in_bag (s : Safe G k A) (non : ∃ x, A x) :
    ∃ R, Node G k R ∧ Sub A (Bag G k R) := by
  obtain ⟨x,ax⟩ := non
  obtain ⟨R,⟨r,v,av,rv⟩,best⟩ :=
    minimum (fun D => Node G k D ∧ Meets A D) (size G)
      ⟨AllV V,root_node G k,x,ax,trivial⟩
  refine ⟨R,r,?_⟩
  intro y ay
  rcases s.closed r av rv y ay with ry | f
  · exact .inl ⟨ry,fun C c cr cy =>
      Nat.not_le_of_lt (cr.lt G) (best C ⟨c,y,ay,cy⟩)⟩
  · exact .inr f

end CliqueCoverage
