import Packing
import Reach
import Charges
import ClassFlags
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N : Nat} {G : Graph (Fin N)} {t : State (Fin N)}

structure Job (G : Graph (Fin N)) where
  table : Sources G
  state : State (Fin N)
  valid : Valid G state
  seed : Fin N
  inside : state.R seed
  active : DecidablePred state.R
  net : @Local N G state.R active
  codes : Codes state
  real : DecidablePred state.real
  bad : DecidablePred state.bad

def start [DecidableRel G.edge] (conn : Connected G.edge (fun _ => True)) (s : Fin N) : Job G :=
  let table := sources G
  letI : DecidablePred (initial (Fin N)).R := fun _ => isTrue trivial
  ⟨table,initial _,valid_start conn,s,trivial,inferInstance,selectRows _ table,
    Codes.first N,fun _ => isTrue trivial,fun _ => isFalse id⟩

variable [DecidableRel G.edge]

def pack (j : Job G) : Frame G j.state :=
  letI := j.active
  letI := j.codes.rel
  letI := j.bad
  assemble j.valid j.seed j.inside j.net

def cardinal (G : Graph (Fin N)) (P : PredV (Fin N)) [DecidablePred P] :=
  G.vertices.countP fun x => decide (P x)

theorem cardinal_eq (P : PredV (Fin N)) [DecidablePred P] (g : Graph (Fin N)) :
    cardinal g P = size g P := by
  unfold size tally cardinal
  congr 1
  funext x
  exact Subsingleton.elim _ _ |> fun (e : (inferInstance : Decidable (P x)) =
      Classical.propDecidable (P x)) => congrArg (@decide (P x)) e

-- The same predicate serves labels, inherited virtual contacts and boundaries.
-- Evaluate it by marking destinations of the selected sources.
@[noinline] def neighbors {R : PredV (Fin N)} [DecidablePred R]
    (net : Local G R) (S : PredV (Fin N)) [DecidablePred S] (sub : Sub S R) :
    Cached (DecidablePred (fun y => ∃ x, S x ∧ G.edge x y)) :=
  let ends := (net.rows.filter fun e => decide (S e.1)).map Prod.snd
  let mask := paint true ends (Vector.replicate N false)
  ⟨fun y => decidable_of_iff (mask[y.val] = true) (by
    simp [mask,painted,ends,List.mem_map,net.spec]
    unfold Sub at sub; grind)⟩

@[noinline] def outsideMask (R : PredV (Fin N)) [DecidablePred R] (net : Local G R) :
    Cached (DecidablePred (Boundary G R)) :=
  let ns := neighbors net R (fun _ r => r)
  ⟨fun y => @instDecidableAnd _ _ (inferInstanceAs (Decidable (¬ R y))) (ns.read y)⟩

@[noinline] def labelMask (c : State (Fin N)) [DecidablePred c.R]
    [DecidableRel c.same] (net : Local G c.R) (z : Fin N) : Cached (DecidablePred (label G c z)) :=
  let ns := neighbors net (fun u => c.R u ∧ c.same z u) (fun _ h => h.1)
  ⟨fun y =>
    letI := ns.read y
    decidable_of_iff (¬ c.R y ∧ ∃ x, (c.R x ∧ c.same z x) ∧ G.edge x y)
      (by simp [label,and_assoc])⟩

@[noinline] def contactMask (t : State (Fin N)) [DecidablePred t.R]
    [DecidablePred t.real] (net : Local G t.R) (R : PredV (Fin N)) [DecidablePred R] :
    Cached (DecidablePred (virtualTouch G t R)) :=
  let ns := neighbors net (fun y => t.R y ∧ ¬ R y ∧ ¬ t.real y) (fun _ h => h.1)
  ⟨fun u =>
    letI := ns.read u
    decidable_of_iff (∃ y, (t.R y ∧ ¬ R y ∧ ¬ t.real y) ∧ G.edge y u)
      (by
        unfold virtualTouch
        constructor
        · rintro ⟨y,⟨a,b,c⟩,e⟩; exact ⟨y,a,b,c,G.symm e⟩
        · rintro ⟨y,a,b,c,e⟩; exact ⟨y,⟨a,b,c⟩,G.symm e⟩)⟩

def childJob (j : Job G) (k : Nat) (d : Fin N → Nat) (f : ∃ r, BFS G j.state r d)
    (tab : Desc.Zones G j.state d) (x : Fin N) (rx : j.state.R x) : Job G := by
  let t := j.state
  let i := d x
  let c := skeleton G t d i x
  letI : DecidablePred t.R := j.active
  letI : DecidableRel t.same := j.codes.rel
  letI : DecidablePred t.real := j.real
  letI : DecidablePred t.bad := j.bad
  letI : DecidablePred c.R := (@cache N c.R (tab.lookup i x)).read
  let codes := j.codes.next f tab k i x
  letI : DecidableRel c.same := codes.rel
  letI : DecidablePred c.real := fun z => inferInstanceAs (Decidable (t.real z ∧ d z = i))
  have val : Valid G (child G k t d i x) := by
    obtain ⟨r,b⟩ := f
    exact valid_child j.valid b
  let slice := selectRows c.R j.table
  refine ⟨j.table,child G k t d i x,val,x,⟨⟨rx,Nat.le_refl _⟩,.start⟩,
    (inferInstance : DecidablePred c.R),slice,codes,
    (inferInstance : DecidablePred c.real),?_⟩
  letI : DecidablePred (virtualTouch G t c.R) := (contactMask t j.net c.R).read
  letI : DecidablePred (child G k t d i x).bad := fun z => by
    letI : DecidablePred (label G c z) := (labelMask c slice z).read
    change Decidable (k < size G (label G c z) ∨
      ∃ u, c.R u ∧ c.same z u ∧ (t.bad u ∨ virtualTouch G t c.R u))
    rw [← cardinal_eq (label G c z) G]
    infer_instance
  letI : DecidablePred (child G k t d i x).R := (inferInstance : DecidablePred c.R)
  exact (byClass codes (child G k t d i x).bad (flag_constant codes) (flag_inside codes)).read

-- Proof argument erased by the compiler. All distances come from Frame.levels.
def LevelLaw (N : Nat) := ∀ {G : Graph (Fin N)} {t : State (Fin N)}
    (f : Frame G t), Valid G t → ∀ k, ∃ r, Pick G k t r ∧ BFS G t r (f.levels k).get

def leaderTest (G : Graph (Fin N)) [DecidableRel G.edge] (j : Job G) (d : Fin N → Nat)
    (tab : Desc.Zones G j.state d) (x : Fin N) : Bool :=
  letI := j.active
  letI := j.codes.rel
  letI := tab.lookup (d x) x
  decide (0 < d x ∧ ∀ y, zone G j.state d (d x) x y → d y = d x → x.val ≤ y.val)

def spawn (law : LevelLaw N) (k : Nat) (j : Job G) : List (Job G) :=
  let frame := pack j
  let d := (frame.levels k).get
  let f : ∃ r, BFS G j.state r d := (law (pack j) j.valid k).imp fun _ p => p.2
  letI := j.active
  let tab := Desc.build frame.view d f
  G.vertices.filterMap fun x =>
    if rx : j.state.R x then
      if leaderTest G j d tab x then some (childJob j k d f tab x rx) else none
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
  letI : DecidablePred (Boundary G j.state.R) := (outsideMask j.state.R j.net).read
  let xs := G.vertices.filter fun x => decide (Boundary G j.state.R x)
  if (∀ x, j.state.R x → ¬ j.state.bad x) ∧ 0 < xs.length ∧ xs.length ≤ k then
    some xs else none

def collectRows (law : LevelLaw N) (k : Nat) : Nat → List (Job G) → List (List (Fin N))
  | 0, js => js.filterMap (candidate k)
  | fuel+1, js => js.filterMap (candidate k) ++ collectRows law k fuel (js.flatMap (spawn law k))

def candidates (law : LevelLaw N) (k : Nat) (conn : Connected G.edge (fun _ => True))
    (s : Fin N) := collectRows law k k [start conn s]
end CliqueCoverage.Engine
