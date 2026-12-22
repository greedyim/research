import Bounds

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {x y z : V}
  {A B C D P R S T X Y Z : PredV V}

-- Equal-sized generated regions sharing a vertex coincide. In
-- particular, a minimum vertex identifier and cardinality form a key.
theorem region_key {n m : Nat} {t u : State V}
    (p : Generated G k n t) (q : Generated G k m u)
    (tx : t.R x) (ux : u.R x) (eq : size G t.R = size G u.R) : t.R = u.R := by
  rcases laminar p q with le | le | off
  · exact le.eq (Classical.byContradiction fun no =>
      (Nat.ne_of_lt (Proper.lt ⟨le,no⟩ G)) eq)
  · exact Sub.eq (Classical.byContradiction fun no =>
      (Nat.ne_of_lt (Proper.lt ⟨le,no⟩ G)) eq.symm) le
  · exact False.elim (off x tx ux)

theorem owner_exists (G : Graph V) (k : Nat) (x : V) :
    ∃ R, Node G k R ∧ Own G k R x := by
  obtain ⟨R,⟨r,rx⟩,best⟩ := minimum (fun T => Node G k T ∧ T x) (size G)
    ⟨AllV V,root_node G k,trivial⟩
  exact ⟨R,r,rx,fun C c cr cx => Nat.not_le_of_lt (cr.lt G) (best C ⟨c,cx⟩)⟩

theorem owner_unique (r : Node G k R) (p : Node G k P)
    (ox : Own G k R x) (px : Own G k P x) : R = P :=
  (bag_below r p (.inl ox) px.1).eq (bag_below p r (.inl px) ox.1)

theorem owner_above (r : Node G k R) (p : Node G k P)
    (f : Boundary G R x) (px : Own G k P x) : Proper R P :=
  ⟨bag_below r p (.inr f) px.1,fun le => f.1 (le x px.1)⟩

theorem occurrence_interval (le : Sub R P) (lt : Sub P D)
    (bx : Bag G k R x) (ox : Own G k D x) : Bag G k P x := by
  by_cases px : P x
  · exact .inl ⟨px,fun C c cp cx => ox.2 C c (cp.thenSub lt) cx⟩
  · exact .inr ((closed_sub le x bx).resolve_left px)

theorem edge_bag (G : Graph V) (k : Nat) (e : G.edge x y) :
    ∃ R, Node G k R ∧ Bag G k R x ∧ Bag G k R y := by
  obtain ⟨R,r,ox⟩ := owner_exists G k x
  obtain ⟨P,p,oy⟩ := owner_exists G k y
  rcases r.order p with rp | pr | off
  · refine ⟨R,r,.inl ox,?_⟩
    by_cases ry : R y
    · exact .inl ⟨ry,fun C c cr cy => oy.2 C c (cr.thenSub rp) cy⟩
    · exact .inr ⟨ry,x,ox.1,e⟩
  · refine ⟨P,p,?_,.inl oy⟩
    by_cases px : P x
    · exact .inl ⟨px,fun C c cp cx => ox.2 C c (cp.thenSub pr) cx⟩
    · exact .inr ⟨px,y,oy.1,G.symm e⟩
  · exact False.elim (off.2 x y ox.1 oy.1 e)

theorem eligibility_by_size (l : Link G k C P) :
    Eligible G k P C ↔ size G (Bag G k P) = size G (Boundary G C) := by
  have le : Sub (Boundary G C) (Bag G k P) := fun _ h => l.lift h
  constructor
  · intro h
    rw [le.eq h.2]
  · intro eq
    exact ⟨l,Classical.byContradiction fun no => Nat.ne_of_lt (Proper.lt ⟨le,no⟩ G) eq.symm⟩

variable [Nonempty V]

-- The true parent occurs among boundary owners and is below every
-- other one. The parent can therefore be found by a minimum-size scan.
theorem parent_index (conn : Connected G.edge (AllV V)) (l : Link G k C P) :
    (∃ x, Boundary G C x ∧ Own G k P x) ∧
    (∀ y D, Boundary G C y → Node G k D → Own G k D y → Sub P D) := by
  constructor
  · obtain ⟨a,ca⟩ := l.low.nonempty
    have exit : ∃ x, P x ∧ Boundary G C x := by
      apply Classical.byContradiction
      intro no
      apply l.lt.2
      apply l.high.connected conn C ⟨a,l.lt.1 a ca,ca⟩
      exact fun z w _ cz pw e => Classical.byContradiction fun nw =>
        no ⟨w,pw,nw,z,cz,e⟩
    obtain ⟨x,px,bx⟩ := exit
    exact ⟨x,bx,(l.lift bx).resolve_right fun f => f.1 px⟩
  · intro y D by' d oy
    exact bag_below l.high d (l.lift by') oy.1

theorem bag_count (conn : Connected G.edge (AllV V)) {rs : List (PredV V)}
    (nd : rs.Nodup) (ok : ∀ R, R ∈ rs → Node G k R) : rs.length ≤ G.vertices.length := by
  apply packing G.vertices (fun R x => Node G k R ∧ Own G k R x) nd
  · intro R mem
    obtain ⟨x,ox⟩ := own_exists conn (ok R mem)
    exact ⟨x,G.covers x,ok R mem,ox⟩
  · exact fun _ _ _ ne h g => ne (owner_unique h.1 g.1 h.2 g.2)

theorem exact_with_bounds (conn : Connected G.edge (AllV V))
    {pick : ChoiceRel V} (pol : Policy G k pick) :
    SeparatorsOut G k pick =
      (fun S => 1 ≤ size G S ∧ size G S ≤ k ∧ Clique G S ∧ ∃ x y, PairMinimal G S x y) ∧
    AtomsOut G k pick = Atom G k := by
  refine ⟨?_,funext fun A => propext (atoms_exact conn pol A)⟩
  funext S
  apply propext
  rw [separators_exact conn pol S]
  constructor
  · rintro ⟨s,x,y,m⟩
    obtain ⟨v,sv⟩ := nonempty_cut conn m
    have pos : size G (fun _ => False) < size G S :=
      strictly (a := v) (fun _ f => False.elim f) sv (fun h => h)
    exact ⟨by omega,s.2,s.1,x,y,m⟩
  · rintro ⟨_,sk,c,m⟩
    exact ⟨⟨c,sk⟩,m⟩

end CliqueCoverage

#print axioms CliqueCoverage.exact_with_bounds
#print axioms CliqueCoverage.laminar
#print axioms CliqueCoverage.clean_laminar
#print axioms CliqueCoverage.bag_safe
#print axioms CliqueCoverage.Safe.in_bag
#print axioms CliqueCoverage.reduced_intersection
#print axioms CliqueCoverage.alternate_edge
#print axioms CliqueCoverage.parent_index
#print axioms CliqueCoverage.bag_count
#print axioms CliqueCoverage.extra_bound
#print axioms CliqueCoverage.call_bound
#print axioms CliqueCoverage.block_bound
#print axioms CliqueCoverage.edge_bound
