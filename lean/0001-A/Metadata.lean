import UnionDAG

set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}

theorem first_union (G : Graph V) (A B : PredV V) :
    firstID G (fun z => A z ∨ B z) = min (firstID G A) (firstID G B) := by
  unfold firstID
  induction G.vertices with
  | nil => rfl
  | cons z l ih =>
    simp only [List.findIdx_cons]
    by_cases az : A z <;> by_cases bz : B z <;>
      simp only [az,bz,or_true,true_or,false_or,decide_true,decide_false,
        Bool.false_eq_true,ite_true,ite_false,ih] <;> omega

theorem joined_index (G : Graph V) (xs : List (PredV V)) :
    smallestID G xs = firstID G (joined xs) := by
  induction xs with
  | nil =>
    exact (List.findIdx_eq_length.mpr (by simp [joined])).symm
  | cons T l ih =>
    have eq : joined (T::l) = fun z => T z ∨ joined l z := by
      funext z
      simp [joined]
    rw [eq,first_union,← ih]
    rfl

theorem joined_size (G : Graph V) {xs : List (PredV V)} (sep : xs.Pairwise Apart) :
    (xs.map (size G)).sum = size G (joined xs) := by
  induction xs with
  | nil => exact (List.countP_eq_zero.mpr (by simp [joined])).symm
  | cons T l ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp sep
    have sub : Sub T (joined (T::l)) := fun z tz => ⟨T,List.mem_cons_self,tz⟩
    have eq : (fun z => joined (T::l) z ∧ ¬ T z) = joined l := by
      funext z
      apply propext
      constructor
      · rintro ⟨⟨A,m,az⟩,no⟩
        rcases List.mem_cons.mp m with rfl | ma
        · exact False.elim (no az)
        · exact ⟨A,ma,az⟩
      · rintro ⟨A,m,az⟩
        exact ⟨⟨A,List.mem_cons_of_mem _ m,az⟩,fun tz => front A m z tz az⟩
    rw [List.map_cons,List.sum_cons,ih tail,size_split G sub,eq]

variable [Nonempty V] {start : V} {edges : List (V × V)}
-- Partition a layer's occurrences by full call identity.
theorem partition (conn : Connected G.edge (AllV V))
    (l : Layer G k start n edges) {p : History V} {o : V} (h : Route G k start n p t o) :
    (parts l p t).Pairwise Apart ∧ joined (parts l p t) = t.R := by
  have v := generated_valid conn h.generated
  constructor
  · apply List.pairwise_map.mpr
    apply (l.separate.filter _).imp_of_mem
    rintro ⟨q,u,b,y⟩ ⟨q',u',b',z⟩ ma mb diff w wy wz
    obtain ⟨m,eq1,eq2⟩ := mem_cut.mp ma
    obtain ⟨m',eq3,eq4⟩ := mem_cut.mp mb
    change q = p at eq1
    change u = t at eq2
    change q' = p at eq3
    change u' = t at eq4
    subst q u q' u'
    have ty : t.R y := (l.good _ m).2
    have tz : t.R z := (l.good _ m').2
    exact diff ⟨rfl,rfl,v.trans ty wy.1 tz wy.2 (v.sym tz wz.1 wz.2)⟩
  · funext z
    apply propext
    constructor
    · rintro ⟨T,m,tz⟩
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact tz.1
    · intro tz
      obtain ⟨a,m,diff⟩ := l.allBlocks ⟨p,t,o,z⟩ ⟨h,tz⟩
      have eq : p = a.path ∧ t = a.state ∧ t.same z a.rep := Classical.byContradiction diff
      have ty : t.R a.rep := eq.2.1.symm ▸ (l.good _ m).2
      refine ⟨cell t a.rep,List.mem_map.mpr ⟨a,?_,rfl⟩,tz,v.sym tz ty eq.2.2⟩
      exact mem_cut.mpr ⟨m,eq.1.symm,eq.2.1.symm⟩

theorem union_metadata (conn : Connected G.edge (AllV V))
    (l : Layer G k start n edges) {p : History V} {o : V} (h : Route G k start n p t o) :
    let xs := parts l p t
    xs ≠ [] ∧ (xs.map (size G)).sum = size G t.R ∧ smallestID G xs = firstID G t.R := by
  obtain ⟨sep,eq⟩ := partition conn l h
  have m : joined (parts l p t) o := eq.symm ▸ h.base
  obtain ⟨T,mem,_⟩ := m
  refine ⟨List.ne_nil_of_mem mem,?_,?_⟩
  · exact (joined_size G sep).trans (congrArg (size G) eq)
  · exact (joined_index G _).trans (congrArg (firstID G) eq)

end DAG
end CliqueCoverage
