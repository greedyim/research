import Packing
import Reach
import Charges
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N : Nat} {G : Graph (Fin N)} {t : State (Fin N)}

structure Job (G : Graph (Fin N)) where
  state : State (Fin N)
  valid : Valid G state
  seed : Fin N
  inside : state.R seed
  active : DecidablePred state.R
  block : DecidableRel state.same
  real : DecidablePred state.real
  bad : DecidablePred state.bad

def start (conn : Connected G.edge (fun _ => True)) (s : Fin N) : Job G where
  state := initial _
  valid := valid_start conn
  seed := s
  inside := trivial
  active := fun _ => isTrue trivial
  block := fun x y => inferInstanceAs (Decidable (x = y))
  real := fun _ => isTrue trivial
  bad := fun _ => isFalse id

variable [DecidableRel G.edge]

def pack (j : Job G) : Frame G j.state :=
  letI := j.active
  letI := j.block
  letI := j.bad
  assemble j.valid j.seed j.inside

@[instance_reducible] def zoneDec (G : Graph (Fin N)) [DecidableRel G.edge] (t : State (Fin N))
    [DecidablePred t.R] [DecidableRel t.same] (d : Fin N → Nat) (i : Nat) (x : Fin N) :
    DecidablePred (zone G t d i x) :=
  fun y => by
    unfold zone component
    letI : DecidablePred (high t d i) := fun _ => by unfold high; infer_instance
    letI : DecidableRel (InZone G t (high t d i)) := fun _ _ => by
      unfold InZone jump; infer_instance
    letI := walkDec (InZone G t (high t d i)) x y
    infer_instance

def cardinal (G : Graph (Fin N)) (P : PredV (Fin N)) [DecidablePred P] :=
  G.vertices.countP fun x => decide (P x)

theorem cardinal_eq (P : PredV (Fin N)) [DecidablePred P] (g : Graph (Fin N)) :
    cardinal g P = size g P := by
  unfold size tally cardinal
  congr 1
  funext x
  exact Subsingleton.elim _ _ |> fun (e : (inferInstance : Decidable (P x)) =
      Classical.propDecidable (P x)) => congrArg (@decide (P x)) e

def childJob (j : Job G) (k : Nat) (d : Fin N → Nat) (f : ∃ r, BFS G j.state r d)
    (x : Fin N) (rx : j.state.R x) : Job G := by
  let t := j.state
  let i := d x
  let c := skeleton G t d i x
  letI : DecidablePred t.R := j.active
  letI : DecidableRel t.same := j.block
  letI : DecidablePred t.real := j.real
  letI : DecidablePred t.bad := j.bad
  letI : DecidablePred c.R := (@cache N c.R (zoneDec G t d i x)).read
  letI : DecidableRel c.same := by
    letI : DecidableRel (zone G t d (i+1)) := zoneDec G t d (i+1)
    exact (@cacheRel N (merged G t d i) (fun _ _ => by unfold merged; infer_instance)).read
  letI : DecidablePred c.real := fun z => inferInstanceAs (Decidable (t.real z ∧ d z = i))
  have val : Valid G (child G k t d i x) := by
    obtain ⟨r,b⟩ := f
    exact valid_child j.valid b
  refine ⟨child G k t d i x,val,x,⟨⟨rx,Nat.le_refl _⟩,.start⟩,
    (inferInstance : DecidablePred c.R),(inferInstance : DecidableRel c.same),
    (inferInstance : DecidablePred c.real),?_⟩
  letI : DecidablePred (child G k t d i x).bad := fun z => by
    letI : DecidablePred (label G c z) := fun _ => by unfold label; infer_instance
    letI : DecidablePred (virtualTouch G t c.R) := fun _ => by unfold virtualTouch; infer_instance
    change Decidable (k < size G (label G c z) ∨
      ∃ u, c.R u ∧ c.same z u ∧ (t.bad u ∨ virtualTouch G t c.R u))
    rw [← cardinal_eq (label G c z) G]
    infer_instance
  exact (cache _).read

-- Proof argument erased by the compiler. All distances come from Frame.levels.
def LevelLaw (N : Nat) := ∀ {G : Graph (Fin N)} {t : State (Fin N)}
    (f : Frame G t), Valid G t → ∀ k, ∃ r, Pick G k t r ∧ BFS G t r (f.levels k).get

def leaderTest (G : Graph (Fin N)) [DecidableRel G.edge] (j : Job G) (d : Fin N → Nat)
    (x : Fin N) : Bool :=
  letI := j.active
  letI := j.block
  letI := zoneDec G j.state d (d x) x
  decide (0 < d x ∧ ∀ y, zone G j.state d (d x) x y → d y = d x → x.val ≤ y.val)

def spawn (law : LevelLaw N) (k : Nat) (j : Job G) : List (Job G) :=
  let d := ((pack j).levels k).get
  let f : ∃ r, BFS G j.state r d := (law (pack j) j.valid k).imp fun _ p => p.2
  letI := j.active
  G.vertices.filterMap fun x =>
    if rx : j.state.R x then
      if leaderTest G j d x then some (childJob j k d f x rx) else none
    else none

def jobs (law : LevelLaw N) (k : Nat) (conn : Connected G.edge (fun _ => True))
    (s : Fin N) : Nat → List (Job G)
  | 0 => [start conn s]
  | n+1 => (jobs law k conn s n).flatMap (spawn law k)

def seen (law : LevelLaw N) (k : Nat) (conn : Connected G.edge (fun _ => True))
    (s : Fin N) (n : Nat) (t : State (Fin N)) :=
  n ≤ k ∧ ∃ j ∈ jobs law k conn s n, j.state = t

def candidate (k : Nat) (j : Job G) : Option (List (Fin N)) :=
  letI := j.active
  letI := j.bad
  letI : DecidablePred (Boundary G j.state.R) := fun _ => by unfold Boundary; infer_instance
  let xs := G.vertices.filter fun x => decide (Boundary G j.state.R x)
  if (∀ x, j.state.R x → ¬ j.state.bad x) ∧ 0 < xs.length ∧ xs.length ≤ k then
    some xs else none

def collectRows (law : LevelLaw N) (k : Nat) : Nat → List (Job G) → List (List (Fin N))
  | 0, js => js.filterMap (candidate k)
  | fuel+1, js => js.filterMap (candidate k) ++ collectRows law k fuel (js.flatMap (spawn law k))

def candidates (law : LevelLaw N) (k : Nat) (conn : Connected G.edge (fun _ => True))
    (s : Fin N) := collectRows law k k [start conn s]
end CliqueCoverage.Engine
