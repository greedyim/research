import Descending

/- Weighted union without path compression. Every nonroot has one permanent
   parent and records the threshold at which the link was made. -/
namespace CliqueCoverage.Engine.Stamp
open Desc
set_option autoImplicit false
variable {q h : Nat}

structure Node (q : Nat) where
  up : Fin q
  tag : Nat
  weight : Nat

abbrev Forest (q : Nat) := Vector (Node q) q

def singletonForest (q : Nat) : Forest q := Vector.ofFn fun x => ⟨x,0,1⟩

def get (f : Forest q) (x : Fin q) := f[x.val]

def steps (q : Nat) := q.log2 + 1

-- Fuel includes the terminal inspection. The proof shows it never runs out.
def climb (f : Forest q) (j : Nat) : Nat → Fin q → Fin q × Nat
  | 0, x => (x,0)
  | n+1, x =>
    let a := get f x
    if a.up = x ∨ a.tag < j then (x,1)
    else
      let r := climb f j n a.up
      (r.1,r.2+1)

def lookup (f : Forest q) (j : Nat) (x : Fin q) := climb f j (steps q) x
def root (f : Forest q) (j : Nat) (x : Fin q) := (lookup f j x).1

def join (f : Forest q) (i : Nat) (u v : Fin q) : Forest q :=
  let a := (get f u).weight
  let b := (get f v).weight
  (f.set u.val ⟨v,i,a⟩).set v.val ⟨v,0,a+b⟩

def combine (f : Forest q) (i : Nat) (u v : Fin q) : Forest q :=
  if (get f u).weight ≤ (get f v).weight then join f i u v else join f i v u

structure Stats (q : Nat) where
  forest : Forest q
  checks : Nat
  merges : Nat
  probes : Nat

def start (q : Nat) : Stats q := ⟨singletonForest q,0,0,0⟩

def insert (i : Nat) (s : Stats q) (e : Edge q) : Stats q :=
  let a := lookup s.forest 0 e.1
  let b := lookup s.forest 0 e.2
  let p := s.probes + a.2 + b.2
  if a.1 = b.1 then ⟨s.forest,s.checks+1,s.merges,p⟩
  else ⟨combine s.forest i a.1 b.1,s.checks+1,s.merges+1,p⟩

def run (i : Nat) : List (Edge q) → Stats q → Stats q
  | [], s => s
  | e::es, s => run i es (insert i s e)

def down (b : Bins q h) : (n : Nat) → n ≤ h → Stats q → Stats q
  | 0, _, s => s
  | i+1, lt, s => down b i (Nat.le_of_succ_le lt) (run i b[i] s)

@[noinline] def build (d : Fin q → Fin h) (es : List (Edge q)) :=
  down (scatter d es (Vector.replicate h [])) h (Nat.le_refl h) (start q)

-- A single deletion needs just the final component IDs.
@[noinline] def colors (es : List (Edge q)) : IDs q :=
  let s := run 0 es (start q)
  Vector.ofFn (root s.forest 0)
end CliqueCoverage.Engine.Stamp
