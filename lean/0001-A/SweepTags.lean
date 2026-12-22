import UnionDAG

set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}

-- A forbidden label stores no vertex data.
-- Read old tags, then add the discarded neighbors at the layer below.
-- Encountering even one virtual discarded neighbor forbids the label.
theorem poisoned_iff :
    poisoned (tag G t) A ↔ ∃ u, A u ∧ t.bad u := by
  simp [poisoned,tag]

theorem label_cell (G : Graph V) (t : State V) (x : V) :
    label G t x = (fun z => ¬ t.R z ∧ ∃ w, cell t x w ∧ G.edge w z) := by
  funext z
  simp only [label,cell,and_assoc]

theorem bad_shared (v : Valid G t) (gen : Generated G k n t) (tx : t.R x)
    (ty : t.R y) (s : t.same x y) (bad : t.bad y) : t.bad x := by
  have e := same_cell v tx ty s
  have lab : label G t x = label G t y := by
    rw [label_cell G t x,label_cell G t y, e]
  cases gen with
  | start => exact False.elim bad
  | @next n p i a prev lt val can pos seed =>
    rcases bad with big | ⟨w,cw,sw,fail⟩
    · left
      exact lab.symm ▸ big
    · exact .inr ⟨w,cw,v.trans tx ty cw s sw,fail⟩

theorem real_singleton (gen : Generated G k n t) (tx : t.R x) (real : t.real x) :
    cell t x = leaf x := by
  induction gen with
  | start =>
    funext z
    exact propext ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩
  | next _ _ val can _ _ ih =>
    rw [level_cell (select G k _ val can).bfs tx real.2]
    exact ih (child_in _ tx) real.1

theorem in_previous_layer (b : BFS G t r d) (cu : (child G k t d i a).R x)
    (ry : t.R y) (ny : ¬ (child G k t d i a).R y) (e : G.edge x y) :
    d x = i ∧ d y + 1 = i := by
  have no : ¬ i ≤ d y := fun h => ny (component_extend cu ⟨ry,h⟩ e)
  have hu := child_sub _ cu
  have le := hu.2
  have lip := b.lip y x ry hu.1 (G.symm e)
  omega

theorem tag_split (v : Valid G t) (b : BFS G t r d)
    (cx : (child G k t d i a).R x)
    (good : ¬ poisoned (tag G t) (cell (child G k t d i a) x)) :
    label G (child G k t d i a) x =
      (fun z => contents (tag G t) (cell (child G k t d i a) x) z ∨
        lower G t d i (cell (child G k t d i a) x) z) := by
  let u := child G k t d i a
  have vu : Valid G u := valid_child v b
  have ok : ∀ w, cell u x w → tag G t w = some (label G t w) := by
    intro w m
    exact ite_eq_right (fun h => good (poisoned_iff.mpr ⟨w,m,h⟩))
  funext z
  apply propext
  constructor
  · rintro ⟨out,w,cw,sw,e⟩
    by_cases rz : t.R z
    · have step := (in_previous_layer b cw rz out e).2
      exact .inr ⟨rz,by omega,w,⟨cw,sw⟩,e⟩
    · exact .inl ⟨w,⟨cw,sw⟩,_,ok w ⟨cw,sw⟩,rz,w,child_in _ cw,t.refl w,e⟩
  · rintro (⟨w,m,S,eq,sz⟩ | ⟨_,lo,w,m,e⟩)
    · rw [ok w m] at eq
      cases eq
      obtain ⟨nz,q,rq,s,e⟩ := sz
      have cq := solid_child b w q m.1 rq s
      exact ⟨fun h => nz (child_in _ h),q,cq,vu.trans cx m.1 cq m.2 (.inl s),e⟩
    · exact ⟨fun cz => Nat.not_le_of_lt lo (child_sub _ cz).2,w,m.1,m.2,e⟩

theorem update_tag (v : Valid G t) (b : BFS G t r d) (cx : (child G k t d i a).R x) :
    let A := cell (child G k t d i a) x
    tag G (child G k t d i a) x =
      aggregate G k (tag G t) A (lower G t d i A) t.real := by
  let u := child G k t d i a
  let W := cell u x
  let E := lower G t d i W
  have eq : u.bad x ↔ k < size G (label G u x) ∨
      (poisoned (tag G t) W ∨ ∃ z, E z ∧ ¬ t.real z) := by
    rw [poisoned_iff]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨w,cw,s,old | ⟨z,rz,nz,virtual,e⟩⟩
      · exact .inl ⟨w,⟨cw,s⟩,old⟩
      · have step := (in_previous_layer (k := k) b cw rz nz e).2
        exact .inr ⟨z,⟨rz,by omega,w,⟨cw,s⟩,e⟩,virtual⟩
    · rintro (⟨w,m,old⟩ | ⟨z,⟨rz,lo,w,m,e⟩,virtual⟩)
      · exact ⟨w,m.1,m.2,.inl old⟩
      · exact ⟨w,m.1,m.2,.inr ⟨z,rz,fun cz => Nat.not_le_of_lt lo (child_sub (k := k) z cz).2,virtual,e⟩⟩
  change (if u.bad x then none else some (label G u x)) =
    cap G k (fun z => contents (tag G t) W z ∨ E z)
      (poisoned (tag G t) W ∨ ∃ z, E z ∧ ¬ t.real z)
  unfold cap
  by_cases fail : poisoned (tag G t) W
  · rw [ite_eq_left (eq.mpr (.inr (.inl fail))),ite_eq_left (Or.inr (Or.inl fail))]
  · have labels : label G u x = (fun z => contents (tag G t) W z ∨ E z) :=
      tag_split v b cx fail
    simp only [eq,labels]
    split <;> simp_all only

-- On the current layer, one representative's label is sufficient.
theorem update_level (gen : Generated G k n t) (v : Valid G t) (b : BFS G t r d)
    (cx : (child G k t d i a).R x) (level : d x = i) :
    tag G (child G k t d i a) x =
      aggregate G k (tag G t) (leaf x) (lower G t d i (cell t x)) t.real := by
  have tx := child_in x cx
  have same : ∀ z, cell t x z → tag G t z = tag G t x := by
    intro z m
    have eq := same_cell v tx m.1 m.2
    have lab : label G t x = label G t z := by
      rw [label_cell G t x,label_cell G t z, eq]
    have iff := Iff.intro (bad_shared v gen tx m.1 m.2)
      (bad_shared v gen m.1 tx (v.sym tx m.1 m.2))
    simp only [tag,iff,lab]
  have replace : ∀ Q : Tag V → Prop, (∃ z, cell t x z ∧ Q (tag G t z)) ↔
      (∃ z, leaf x z ∧ Q (tag G t z)) := by
    intro Q
    constructor
    · rintro ⟨z,m,h⟩
      exact ⟨x,rfl,same z m ▸ h⟩
    · rintro ⟨z,eq,h⟩
      change x = z at eq
      subst z
      exact ⟨x,cell_here tx,h⟩
  have e : contents (tag G t) (cell t x) = contents (tag G t) (leaf x) :=
    funext fun z => propext (replace (fun w => ∃ S, w = some S ∧ S z))
  have f : poisoned (tag G t) (cell t x) ↔ poisoned (tag G t) (leaf x) :=
    replace (fun w => w = none)
  rw [update_tag v b cx]
  simp only [level_cell b cx level,aggregate,e,f]

-- The block arriving from index i+1 inherits only OLD labels.
theorem update_deep (v : Valid G t) (b : BFS G t r d)
    (cx : (child G k t d i a).R x) (deep : i < d x) :
    tag G (child G k t d i a) x =
      aggregate G k (tag G t) (zone G t d (i+1) x) (empty V) t.real := by
  have eq : lower G t d i (zone G t d (i+1) x) = empty V := by
    funext z
    apply propext
    refine ⟨?_,False.elim⟩
    rintro ⟨rz,lo,w,h,e⟩
    have hw := component_sub w h
    have le := hw.2
    have lip := b.lip z w rz hw.1 (G.symm e)
    omega
  rw [update_tag v b cx]
  simp only [deep_cell b cx deep,eq]

end DAG
end CliqueCoverage
