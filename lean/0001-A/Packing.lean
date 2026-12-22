import Chooser

/- Reference constructor. Its use of finite scans is independent of the
   adjacency-list BFS bound. Runtime inputs are decidable predicates. -/
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N : Nat} {G : Graph (Fin N)} {t : State (Fin N)}

structure Frame (G : Graph (Fin N)) (t : State (Fin N)) where
  q : Nat
  adj : Adj q
  view : Layout G t adj
  labels : Labels N q
  ok : Encodes view labels
  seed : Fin q

structure LevelTable (N : Nat) where
  get : Fin N → Nat

@[noinline] def Frame.levels (f : Frame G t) (k : Nat) : LevelTable N :=
  let o := decideCall k f.adj f.labels f.seed (Vector.replicate N false)
  ⟨fun x => distance o.wave (f.view.id x)⟩

variable [DecidablePred t.R] [DecidableRel t.same]

def lead (t : State (Fin N)) [DecidablePred t.R] [DecidableRel t.same] (x : Fin N) :=
  ((List.finRange N).find? (fun y => decide (t.R y ∧ t.same x y))).getD x

theorem lead_spec (x : Fin N) (rx : t.R x) : t.R (lead t x) ∧ t.same x (lead t x) := by
  unfold lead
  cases eq : (List.finRange N).find? (fun y => decide (t.R y ∧ t.same x y)) with
  | none => exact ⟨rx,t.refl x⟩
  | some y =>
    have ok := List.find?_some eq
    exact of_decide_eq_true ok

theorem lead_same (v : Valid G t) {x y : Fin N} (rx : t.R x) (ry : t.R y) (xy : t.same x y) :
    lead t x = lead t y := by
  have f : (fun z => decide (t.R z ∧ t.same x z)) =
      (fun z => decide (t.R z ∧ t.same y z)) := by
    funext z
    have iff : t.R z ∧ t.same x z ↔ t.R z ∧ t.same y z :=
      ⟨fun h => ⟨h.1,v.trans ry rx h.1 (v.sym rx ry xy) h.2⟩,
       fun h => ⟨h.1,v.trans rx ry h.1 xy h.2⟩⟩
    simp only [iff]
  unfold lead
  rw [f]
  cases eq : (List.finRange N).find? (fun z => decide (t.R z ∧ t.same y z)) with
  | some => rfl
  | none =>
    have h := List.find?_eq_none.mp eq y (List.mem_finRange y)
    simp [ry,t.refl y] at h

def leaders (t : State (Fin N)) [DecidablePred t.R] [DecidableRel t.same] :=
  (List.finRange N).filter fun x => decide (t.R x ∧ lead t x = x)

theorem mem_leaders (x : Fin N) : x ∈ leaders t ↔ t.R x ∧ lead t x = x := by
  simp [leaders]

theorem in_pool (v : Valid G t) (x : Fin N) (rx : t.R x) : lead t x ∈ leaders t := by
  obtain ⟨r,e⟩ := lead_spec x rx
  exact (mem_leaders _).mpr ⟨r,(lead_same v rx r e).symm⟩

def number (v : Valid G t) (s : Fin N) (rs : t.R s) (x : Fin N) :
    Fin (leaders t).length :=
  if h : t.R x then ⟨_,List.idxOf_lt_length_of_mem (in_pool v x h)⟩
  else ⟨_,List.idxOf_lt_length_of_mem (in_pool v s rs)⟩

theorem numbered (v : Valid G t) (s : Fin N) (rs : t.R s) (x : Fin N) (rx : t.R x) :
    (leaders t).get (number v s rs x) = lead t x := by
  unfold number
  rw [dite_eq_left rx]
  exact List.getElem_idxOf _

theorem back (v : Valid G t) (s : Fin N) (rs : t.R s) (i : Fin (leaders t).length) :
    number v s rs ((leaders t).get i) = i := by
  obtain ⟨rx,e⟩ := (mem_leaders _).mp (List.get_mem (leaders t) i)
  have nd : (leaders t).Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  apply Fin.ext
  unfold number
  rw [dite_eq_left rx]
  simp only [e]
  exact nd.idxOf_getElem _ _

theorem num_same (v : Valid G t) (s : Fin N) (rs : t.R s) (x y : Fin N) (rx : t.R x)
    (ry : t.R y) : t.same x y ↔ number v s rs x = number v s rs y := by
  constructor
  · intro e
    apply Fin.ext
    unfold number
    rw [dite_eq_left rx,dite_eq_left ry]
    simp only [lead_same v rx ry e]
  · intro e
    have eq := congrArg (leaders t).get e
    rw [numbered v s rs _ rx,numbered v s rs _ ry] at eq
    obtain ⟨r,p⟩ := lead_spec x rx
    obtain ⟨r',p'⟩ := lead_spec y ry
    rw [eq] at p
    exact v.trans rx r' ry p (v.sym ry r' p')


variable [DecidableRel G.edge] [DecidablePred t.bad]

def incident (G : Graph (Fin N)) (t : State (Fin N)) [DecidableRel G.edge] [DecidablePred t.R]
    {q : Nat} (id : Fin N → Fin q) (i j : Fin q) :=
  (List.finRange N).any fun x => decide (t.R x ∧ id x = i) &&
    (List.finRange N).any fun y => decide (t.R y ∧ id y = j ∧ G.edge x y)

def adjacency (G : Graph (Fin N)) (t : State (Fin N)) [DecidableRel G.edge] [DecidablePred t.R]
    {q : Nat} (id : Fin N → Fin q) : Adj q :=
  Vector.ofFn fun i => (List.finRange q).filter fun j => decide (i ≠ j) && incident G t id i j

omit [DecidableRel t.same] [DecidablePred t.bad] in
theorem adj_mem {q : Nat} (id : Fin N → Fin q) (i j : Fin q) :
    j ∈ (adjacency G t id)[i.val] ↔
    i ≠ j ∧ ∃ x y, t.R x ∧ t.R y ∧ id x = i ∧ id y = j ∧ G.edge x y := by
  simp [adjacency,incident,List.any_eq_true]
  grind

def layout (v : Valid G t) (s : Fin N) (rs : t.R s) :
    Layout G t (adjacency G t (number v s rs)) where
  id := number v s rs
  rep := (leaders t).get
  inside i := ((mem_leaders _).mp (List.get_mem (leaders t) i)).1
  sectionID := back v s rs
  same := num_same v s rs
  visible x y rx ry e ne := (adj_mem _ _ _).mpr ⟨ne,x,y,rx,ry,rfl,rfl,e⟩
  sound _ _ m := ((adj_mem _ _ _).mp m).2

def rawLabel (G : Graph (Fin N)) (t : State (Fin N)) [DecidableRel G.edge]
    [DecidablePred t.R] [DecidableRel t.same] (x : Fin N) :=
  (List.finRange N).filter fun y => decide (¬ t.R y) &&
    (List.finRange N).any fun z => decide (t.R z ∧ t.same x z ∧ G.edge z y)

omit [DecidablePred t.bad] in
theorem raw_mem (x y : Fin N) : y ∈ rawLabel G t x ↔ label G t x y := by
  simp [rawLabel,List.any_eq_true,label]

variable {q : Nat} {a : Adj q}

def makeLabels (b : Layout G t a)
    : Labels N q :=
  Vector.ofFn fun i => if t.bad (b.rep i) then none else some (rawLabel G t (b.rep i))

theorem make_exact (v : Valid G t) (b : Layout G t a) : Encodes b (makeLabels b) := by
  constructor
  · intro i; simp [makeLabels]
  · intro i
    simp only [row,makeLabels,Vector.getElem_ofFn,Fin.eta]
    split
    · exact List.nodup_nil
    · exact List.Pairwise.filter _ (List.nodup_finRange _)
  · intro x rx good y
    simp only [row,makeLabels,Vector.getElem_ofFn,Fin.eta] at good ⊢
    split
    · rename_i bad; simp [bad] at good
    · rw [Option.getD_some,raw_mem]
      have r := b.inside (b.id x)
      have e := (b.same _ _ r rx).mpr (b.sectionID _)
      constructor
      · rintro ⟨out,z,rz,sz,edge⟩
        exact ⟨out,z,rz,v.trans rx r rz (v.sym r rx e) sz,edge⟩
      · rintro ⟨out,z,rz,sz,edge⟩
        exact ⟨out,z,rz,v.trans r rx rz e sz,edge⟩

def assemble (v : Valid G t) (s : Fin N) (rs : t.R s) : Frame G t :=
  let b := layout v s rs
  ⟨_,_,b,makeLabels b,make_exact v b,b.id s⟩

end CliqueCoverage.Engine
