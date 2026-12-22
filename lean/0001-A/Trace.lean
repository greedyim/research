import Lists

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}

variable [Nonempty V] {start : V} {edges : List (V × V)} {d : Nat}

theorem Route.base_eq {p : History V} {t : State V} {a b : V}
    (h : Route G k start d p t a) (g : Route G k start d p t b) : a = b := by
  cases h <;> cases g <;> rfl

-- The occurrence with the distinguished block is used once per call.
theorem calls_cover (l : Layer G k start d edges) {t : State V} (g : Generated G k d t) :
    ∃ a, a ∈ calls l ∧ a.state = t := by
  obtain ⟨p,o,r⟩ := routes_cover g start
  obtain ⟨⟨q,u,b,x⟩,mem,h⟩ := l.allBlocks ⟨p,t,o,o⟩ ⟨r,r.base⟩
  have eq : p = q ∧ t = u ∧ t.same o x := Classical.byContradiction h
  obtain ⟨rfl,rfl,s⟩ := eq
  have v : Route G k start d p t b := (l.good _ mem).1
  have e : o = b := r.base_eq v
  subst b
  exact ⟨_,mem_cut.mpr ⟨mem,s⟩,rfl⟩

theorem calls_bound (conn : Connected G.edge (AllV V))
    (l : Layer G k start (d+1) edges) : (calls l).length ≤ G.vertices.length - 1 := by
  have sep : ((calls l).map rebased).Pairwise Separate := by
    apply List.pairwise_map.mpr
    have sep0 : (calls l).Pairwise Separate := l.separate.filter _
    apply sep0.imp_of_mem
    rintro ⟨p,t,a,x⟩ ⟨q,u,b,y⟩ ha hb diff ⟨hp,ht,s⟩
    change p = q at hp
    change t = u at ht
    change t.same a b at s
    subst q u
    obtain ⟨ma,ax⟩ := mem_cut.mp ha
    obtain ⟨mb,by'⟩ := mem_cut.mp hb
    obtain ⟨ra,rx⟩ := l.good _ ma
    obtain ⟨rb,ry⟩ := l.good _ mb
    have v : Valid G t := generated_valid conn ra.generated
    exact diff ⟨rfl,rfl,v.trans rx ra.base ry (v.sym ra.base rx ax)
      (v.trans ra.base rb.base ry s by')⟩
  rw [← List.length_map (f := rebased)]
  apply call_bound (k := k) (start := start) (n := d) sep
  intro a ma
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp ma
  have r := (l.good b (mem_cut.mp mb).1).1
  exact ⟨⟨r,r.base⟩,rfl⟩

-- The initial region has empty boundary, so only depths 1,...,k contribute.
theorem log_catalog (L : ∀ d, Layer G k start d edges) : Catalog G k (logRows L) := by
  intro T
  unfold logRows
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i,_,mem⟩
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    obtain ⟨c,pass⟩ := mem_cut.mp ma
    have route := ((L (i+1)).good a (mem_cut.mp c).1).1
    unfold Passes at pass
    rw [union_boundary] at pass
    exact ⟨_,_,route.generated,rfl,pass⟩
  · rintro ⟨d,t,g,rfl,clean,lo,hi⟩
    cases d with
    | zero =>
      cases g
      have empty : size G (Boundary G (initial V).R) = 0 :=
        List.countP_eq_zero.mpr fun _ _ h => (of_decide_eq_true h).1 trivial
      omega
    | succ d =>
      obtain ⟨a,ma,eq⟩ := calls_cover (L (d+1)) g
      have limit := ((L (d+1)).good a (mem_cut.mp ma).1).1.depth
      refine ⟨d,List.mem_range.mpr limit,List.mem_map.mpr ⟨a,mem_cut.mpr ⟨ma,?_⟩,?_⟩⟩
      · unfold Passes
        rw [eq,union_boundary]
        exact ⟨clean,lo,hi⟩
      · exact congrArg State.R eq

omit [Nonempty V] in
theorem sum_cap {α : Type} (f : α → Nat) (l : List α) (b : Nat)
    (ok : ∀ x, x ∈ l → f x ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun y m => ok y (List.mem_cons_of_mem _ m))
      (ok x List.mem_cons_self)

theorem record_bound (conn : Connected G.edge (AllV V)) (L : ∀ d, Layer G k start d edges) :
    (logRows L).length ≤ k * (G.vertices.length - 1) := by
  unfold logRows
  rw [List.length_flatMap]
  have h := sum_cap (fun i => (rowsAt (L (i+1))).length) (List.range k)
    (G.vertices.length - 1) (by
      intro i _
      simp only [rowsAt,List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (calls_bound conn _))
  rw [List.length_range] at h
  exact h

theorem search_to_lists (conn : Connected G.edge (AllV V)) {pick : ChoiceRel V}
    (pol : Policy G k pick) (L : ∀ d, Layer G k start d edges) :
    (∀ S, S ∈ separatorRows G k pick (logRows L) ↔ Target G k S) ∧
    (separatorRows G k pick (logRows L)).Nodup ∧
    (∀ A, A ∈ atomRows G k pick (logRows L) ↔ Atom G k A) ∧
    (atomRows G k pick (logRows L)).Nodup :=
  lists_exact conn pol (log_catalog L)

end CliqueCoverage
