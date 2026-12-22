import Reach
import Chooser
import LocalEdges

/- Number the active blocks and project the active sources.
   Internal records keep multiplicity. External endpoints form set labels. -/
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

-- Pass the pool explicitly so that numbering a vertex never rebuilds
-- the list of all representatives.
@[noinline] def rankIn (pool : List (Fin N)) (eq : pool = leaders t)
    (v : Valid G t) (s : Fin N) (rs : t.R s) (x : Fin N) : Fin (leaders t).length :=
  if h : t.R x then
    ⟨pool.idxOf (lead t x), by rw [eq]; exact List.idxOf_lt_length_of_mem (in_pool v x h)⟩
  else
    ⟨pool.idxOf (lead t s), by rw [eq]; exact List.idxOf_lt_length_of_mem (in_pool v s rs)⟩

def number (v : Valid G t) (s : Fin N) (rs : t.R s) (x : Fin N) :
    Fin (leaders t).length := rankIn (leaders t) rfl v s rs x

theorem numbered (v : Valid G t) (s : Fin N) (rs : t.R s) (x : Fin N) (rx : t.R x) :
    (leaders t).get (number v s rs x) = lead t x := by
  unfold number rankIn
  rw [dite_eq_left rx]
  exact List.getElem_idxOf _

theorem back (v : Valid G t) (s : Fin N) (rs : t.R s) (i : Fin (leaders t).length) :
    number v s rs ((leaders t).get i) = i := by
  obtain ⟨rx,e⟩ := (mem_leaders _).mp (List.get_mem (leaders t) i)
  have nd : (leaders t).Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  apply Fin.ext
  unfold number rankIn
  rw [dite_eq_left rx]
  simp only [e]
  exact nd.idxOf_getElem _ _

theorem num_same (v : Valid G t) (s : Fin N) (rs : t.R s) (x y : Fin N) (rx : t.R x)
    (ry : t.R y) : t.same x y ↔ number v s rs x = number v s rs y := by
  constructor
  · intro e
    apply Fin.ext
    unfold number rankIn
    rw [dite_eq_left rx,dite_eq_left ry]
    simp only [lead_same v rx ry e]
  · intro e
    have eq := congrArg (leaders t).get e
    rw [numbered v s rs _ rx,numbered v s rs _ ry] at eq
    obtain ⟨r,p⟩ := lead_spec x rx
    obtain ⟨r',p'⟩ := lead_spec y ry
    rw [eq] at p
    exact v.trans rx r' ry p (v.sym ry r' p')

@[noinline] def representatives (pool : List (Fin N)) : Cached (Fin pool.length → Fin N) :=
  ⟨pool.get⟩

def layout (v : Valid G t) (s : Fin N) (rs : t.R s)
    (net : Local G t.R) (id : Fin N → Fin (leaders t).length)
    (ids : ∀ x, id x = number v s rs x) :
    Layout G t (localProject t.R id net).adj where
  id := id
  rep := (representatives (leaders t)).read
  inside i := ((mem_leaders _).mp (List.get_mem (leaders t) i)).1
  sectionID i := (ids _).trans (back v s rs i)
  same x y rx ry := by rw [ids,ids]; exact num_same v s rs x y rx ry
  visible x y rx ry e ne := ((localSpec t.R id net).1 _ _).mpr ⟨ne,x,y,rx,ry,rfl,rfl,e⟩
  sound i j m := (((localSpec t.R id net).1 i j).mp m).2

variable {q : Nat} {a : Adj q}

def external (xs : List (Fin N)) :=
  let marked := paint true xs (Vector.replicate N false)
  (List.finRange N).filter fun x => marked[x.val]

theorem mem_external (xs : List (Fin N)) (x : Fin N) : x ∈ external xs ↔ x ∈ xs := by
  simp [external,painted]

variable [DecidablePred t.bad]

def makeLabels (b : Layout G t a) (ls : Vector (List (Fin N)) q) : Labels N q :=
  Vector.ofFn fun i => if t.bad (b.rep i) then none else some (external ls[i.val])

omit [DecidableRel t.same] in
theorem make_exact (b : Layout G t a) (net : Local G t.R) :
    Encodes b (makeLabels b (localProject t.R b.id net).boundary) := by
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
    · rw [Option.getD_some,mem_external,(localSpec t.R b.id net).2.1]
      constructor
      · rintro ⟨out,z,rz,eq,e⟩
        exact ⟨out,z,rz,(b.same x z rx rz).mpr eq.symm,e⟩
      · rintro ⟨out,z,rz,same,e⟩
        exact ⟨out,z,rz,((b.same x z rx rz).mp same).symm,e⟩

@[noinline] def assemble (v : Valid G t) (s : Fin N) (rs : t.R s) (net : Local G t.R) : Frame G t :=
  let pool := leaders t
  let table := Vector.ofFn (rankIn pool rfl v s rs)
  let id := fun x : Fin N => table[x.val]
  let p := localProject t.R id net
  let b := layout v s rs net id (by intro x; simp [id,table,pool,number])
  ⟨_,p.adj,b,makeLabels b p.boundary,make_exact b net,b.id s⟩

end CliqueCoverage.Engine
