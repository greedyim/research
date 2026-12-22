import Frontier

/- Bucket an adjacency record at the lower of the two heights. Process the
   buckets from high to low. A label vector is immutable once published as
   a snapshot. No vertex or edge of the original graph is needed here. -/
namespace CliqueCoverage.Engine.Desc
set_option autoImplicit false
variable {q h : Nat}

abbrev Edge (q : Nat) := Fin q × Fin q
abbrev IDs (q : Nat) := Vector (Fin q) q
abbrev Bins (q h : Nat) := Vector (List (Edge q)) h

def arcs (a : Adj q) : List (Edge q) :=
  (List.finRange q).flatMap fun x => a[x.val].map fun y => (x,y)

def key (d : Fin q → Fin h) (e : Edge q) := min (d e.1) (d e.2)

def scatter (d : Fin q → Fin h) : List (Edge q) → Bins q h → Bins q h
  | [], b => b
  | e::es, b =>
    let i := key d e
    scatter d es (b.set i.val (e :: b[i.val]))

structure Parts (q : Nat) where
  ids : IDs q
  checks : Nat
  merges : Nat

def fresh (q : Nat) : Parts q := ⟨Vector.ofFn id, 0, 0⟩

def link (s : Parts q) (e : Edge q) : Parts q :=
  let u := s.ids[e.1.val]
  let v := s.ids[e.2.val]
  if u = v then {s with checks := s.checks+1} else
    ⟨s.ids.map (fun z => if z = u then v else z), s.checks+1, s.merges+1⟩

def batch : List (Edge q) → Parts q → Parts q
  | [], s => s
  | e::es, s => batch es (link s e)

structure Index (q h : Nat) where
  last : Parts q
  atHeight : Vector (IDs q) h

def descend (b : Bins q h) : (n : Nat) → n ≤ h → Index q h → Index q h
  | 0, _, t => t
  | n+1, lt, t =>
    let s := batch b[n] t.last
    descend b n (Nat.le_of_succ_le lt) ⟨s, t.atHeight.set n s.ids⟩

@[noinline] def sweep (d : Fin q → Fin h) (es : List (Edge q)) : Index q h :=
  let b := scatter d es (Vector.replicate h [])
  let s := fresh q
  descend b h (Nat.le_refl _) ⟨s, Vector.replicate h s.ids⟩

def together (t : Index q h) (i : Fin h) (x y : Fin q) :=
  t.atHeight[i.val][x.val] = t.atHeight[i.val][y.val]

end CliqueCoverage.Engine.Desc
