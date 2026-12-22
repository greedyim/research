import Recursive
import Specification
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N : Nat} (G : Graph (Fin N)) [DecidableRel G.edge]
abbrev Row (N : Nat) := List (Fin N)
def asSet (xs : Row N) : PredV (Fin N) := fun x => x ∈ xs
def normalize (xs : Row N) := G.vertices.filter fun x => decide (x ∈ xs)

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x::xs =>
    let tail := dedup xs
    if x ∈ tail then tail else x :: tail

-- A cached reachability row, with the deleted vertices absent.
def remaining (S : PredV (Fin N)) [DecidablePred S] (x : Fin N) :=
  let E := InZone G (initial (Fin N)) (fun y => ¬ S y)
  letI : DecidableRel E := fun _ _ => by unfold E InZone jump initial; infer_instance
  if S x then [] else flood E x N

-- Minimality for a fixed pair is tested by restoring one vertex at a time.
def accept (k : Nat) (xs : Row N) : Bool :=
  let S := asSet xs
  letI : DecidablePred S := fun y => inferInstanceAs (Decidable (y ∈ xs))
  let roads := Vector.ofFn fun x => remaining G S x
  decide ((∀ x y, S x → S y → x ≠ y → G.edge x y) ∧ cardinal G S ≤ k ∧
    ∃ x y, ¬ S x ∧ ¬ S y ∧ y ∉ roads[x.val] ∧
    ∀ z, S z → y ∈ remaining G (fun a => S a ∧ a ≠ z) x)

def cuts (law : LevelLaw N) (k : Nat) (conn : Connected G.edge (fun _ => True)) (s : Fin N) :=
  (dedup ((candidates law k conn s).map (normalize G))).filter (accept G k)

-- For each deleted set, intersect the current pieces with each closed side.
-- A pivot in the separator contributes just the separator itself.
def pieces : List (Row N) → List (Row N)
  | [] => [G.vertices]
  | xs :: rest =>
    let prev := pieces rest
    letI : DecidablePred (asSet xs) := fun y => inferInstanceAs (Decidable (y ∈ xs))
    dedup (G.vertices.flatMap fun x =>
      let comp := remaining G (asSet xs) x
      prev.map fun A => A.filter fun y => decide (y ∈ xs ∨ y ∈ comp))

def maximalRows (rows : List (Row N)) :=
  rows.filter fun A => decide (∀ B ∈ rows, (∀ x ∈ A, x ∈ B) → ∀ x ∈ B, x ∈ A)

def solve (law : LevelLaw N) (k : Nat) (conn : Connected G.edge (fun _ => True)) (s : Fin N) :=
  let out := cuts G law k conn s
  (out, dedup ((maximalRows (pieces G out)).map (normalize G)))

end CliqueCoverage.Engine
