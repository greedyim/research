import Recursive

/- A replay of the actual lists of jobs, preserving multiplicity. The
   counter is separate from the solver, which need not run it. -/
namespace CliqueCoverage.Engine.Cost
set_option autoImplicit false
open Desc
variable {N : Nat} {G : Graph (Fin N)}
def allRows (s : Sources G) : List (Edge N) :=
  G.vertices.flatMap fun (x : Fin N) => (s.out[x.val]).map fun (y : Fin N) => (x,y)

def localSize (p : Job G) : Nat :=
  letI := p.active
  p.net.rows.length

def owns (x : Fin N) (p : Job G) := @decide (p.state.R x) (p.active x)

def dist (k : Nat) (p : Job G) := ((pack p).levels k).get

def arity (p : Job G) := (pack p).q
def lengthQ (p : Job G) := slots (pack p).adj (List.finRange (pack p).q)

def extra (p : Job G) := (pack p).q - 1

-- Dynamic operations from the two BFS passes (when needed) and the
-- descending sweep. Six is the comparison and join allowance per link.
def core (law : LevelLaw N) (k : Nat) (p : Job G) :=
  let b := pack p
  let o := decideCall k b.adj b.labels b.seed (Vector.replicate N false)
  let d := (b.levels k).get
  let f : ∃ r, BFS G p.state r d := (law (pack p) p.valid k).imp fun _ h => h.2
  let z := Stamp.build (heights b.view d f) (arcs b.adj)
  o.visits + z.checks + z.probes + 6*z.merges

def sumOn {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

variable [DecidableRel G.edge]
-- The terminal frontier is inspected for candidates but does not expand.
def expanded (law : LevelLaw N) (k : Nat) : Nat → List (Job G) → List (Job G)
  | 0, _ => []
  | n+1, js => js ++ expanded law k n (js.flatMap (spawn law k))

def calls (law : LevelLaw N) (k : Nat) (conn : Connected G.edge (fun _ => True)) (s : Fin N) :=
  expanded law k k [start conn s]

def inputSize (G : Graph (Fin N)) [DecidableRel G.edge] :=
  (allRows (sources G)).length

-- An audit of fill with the list of vertices at which it evaluates P.
def history (p : Job G) (P : PredV (Fin N)) [DecidablePred P] :
    List (Fin N) → Flags → Flags × List (Fin N)
  | [], m => (m,[])
  | x::xs, m =>
    let i := p.codes.ids[x.val]
    if m[i]?.isSome then history p P xs m
    else
      let r := history p P xs (m.insert i (decide (P x)))
      (r.1, x::r.2)

def members (p : Job G) := (List.finRange N).filter fun x => owns x p

def misses (p : Job G) :=
  letI := p.bad
  (history p p.state.bad (members p) ∅).2.length

-- One allowance each for listing, outsideMask and projection, plus a
-- labelMask per cache miss. Include the last level for a uniform bound.
def rowCharge (p : Job G) := (3 + misses p) * localSize p

-- A child can also scan its parent's list for virtual contacts.
def contactCharge (law : LevelLaw N) (k : Nat) (p : Job G) :=
  (spawn law k p).length * localSize p

end CliqueCoverage.Engine.Cost
