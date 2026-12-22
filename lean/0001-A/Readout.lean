import Recursive
import Specification
import SideIndex
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N : Nat} (G : Graph (Fin N)) [DecidableRel G.edge]
def normalize (xs : Row N) := G.vertices.filter fun x => decide (x ∈ xs)

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x::xs =>
    let tail := dedup xs
    if x ∈ tail then tail else x :: tail

def boundedClique (k : Nat) (xs : Row N) :=
  let S := asSet xs
  letI : DecidablePred S := fun y => inferInstanceAs (Decidable (y ∈ xs))
  decide ((∀ x y, S x → S y → x ≠ y → G.edge x y) ∧ cardinal G S ≤ k)

-- Once per color, check that every deleted vertex has a neighbor there.
def fullColor (v : View G) (c : Fin N) : Bool :=
  v.cut.all fun z => G.vertices.any fun y =>
    v.live y && decide (v.color y = c) && decide (G.edge y z)

def hasTwo (v : View G) : Bool :=
  let full := (v.keys G.vertices).filter (fullColor G v)
  full.any fun x => full.any fun y => decide (x ≠ y)

def tested (law : LevelLaw N) (k : Nat) (conn : Connected G.edge (fun _ => True)) (s : Fin N) :=
  let net := network G
  let rows := dedup ((candidates law k conn s).map (normalize G))
  ((rows.filter (boundedClique G k)).map (view net)).filter (hasTwo G)

def pieces : List (View G) → List (Row N)
  | [] => [G.vertices]
  | v :: rest => dedup ((pieces rest).flatMap v.split)

def maximalRows (rows : List (Row N)) :=
  rows.filter fun A => decide (∀ B ∈ rows, (∀ x ∈ A, x ∈ B) → ∀ x ∈ B, x ∈ A)

def solve (law : LevelLaw N) (k : Nat) (conn : Connected G.edge (fun _ => True)) (s : Fin N) :=
  let out := tested G law k conn s
  (out.map View.cut, dedup ((maximalRows (pieces G out)).map (normalize G)))

end CliqueCoverage.Engine
