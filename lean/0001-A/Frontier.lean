import CliqueCoverage

/- Dense block IDs, adjacency lists with multiplicity and a distance table.
   The executable part contains no predicates on the original graph. -/
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {q : Nat}
abbrev Adj (q : Nat) := Vector (List (Fin q)) q

structure Wave (q : Nat) where
  dist : Vector (Option Nat) q
  front : List (Fin q)
  visits : Nat

def scan (i : Nat) : List (Fin q) → Wave q → Wave q
  | [], s => s
  | x :: xs, s =>
    let next := if s.dist[x.val].isSome then s else
      {s with dist := s.dist.set x.val (some i), front := x :: s.front}
    scan i xs {next with visits := s.visits + 1}

def expand (a : Adj q) (i : Nat) : List (Fin q) → Wave q → Wave q
  | [], s => s
  | x :: xs, s =>
    expand a i xs (scan i a[x.val] {s with visits := s.visits + 1})

def loop (a : Adj q) : Nat → Nat → Wave q → Wave q
  | 0, _, s => s
  | fuel+1, i, s => if s.front.isEmpty then s else
    loop a fuel (i+1) (expand a (i+1) s.front {s with front := []})

def bfs (a : Adj q) (r : Fin q) :=
  loop a q 0 ⟨(Vector.replicate q none).set r.val (some 0), [r], 0⟩

def slots (a : Adj q) (xs : List (Fin q)) :=
  (xs.map fun x => a[x.val].length).sum

def distance (s : Wave q) (x : Fin q) := s.dist[x.val].getD 0

-- The quotient may contain repeated incidences, including edges inside a block.
-- An undirected original edge must be visible in both directions between blocks.
structure Layout {V : Type} (G : Graph V) (t : State V) (a : Adj q) where
  id : V → Fin q
  rep : Fin q → V
  inside : ∀ x, t.R (rep x)
  sectionID : ∀ x, id (rep x) = x
  same : ∀ x y, t.R x → t.R y → (t.same x y ↔ id x = id y)
  visible : ∀ x y, t.R x → t.R y → G.edge x y → id x ≠ id y → id y ∈ a[(id x).val]
  sound : ∀ i j : Fin q, j ∈ a[i.val] → ∃ x y, t.R x ∧ t.R y ∧ id x = i ∧ id y = j ∧ G.edge x y

end CliqueCoverage.Engine
