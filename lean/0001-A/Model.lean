-- Common definitions for the challenge and proof. No downstream proof imports.
import CliqueCoverage

-- Regions
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k n m : Nat} {t u w : State V}
  {i j : Nat} {r x y a b : V} {d : V → Nat} {X Y Z : PredV V}
inductive Down (G : Graph V) (k : Nat) : State V → State V → Nat → Prop
  | refl {t : _} : Down G k t t 0
  | step {t : _}{u : _}{i : _}{a : _}{n : _} (v : Valid G t) (can : CanSplit t)
      (tail : Down G k (child G k t (select G k t v can).dist i a) u n) :
      Down G k t u (n+1)
def Clean (t : State V) := ∀ x, t.R x → ¬ t.bad x
def Solid (t : State V) (X : PredV V) :=
  ∀ x y, X x → t.R y → t.same x y → X y
def Ordered (G : Graph V) (X Y : PredV V) :=
  Sub X Y ∨ Sub Y X ∨ (Apart X Y ∧ ∀ x y, X x → Y y → ¬ G.edge x y)
def Compatible (G : Graph V) (u w : State V) :=
  Sub u.R w.R ∨ Sub w.R u.R ∨ (Apart u.R w.R ∧
    (Clean u → Clean w → ∀ x y, u.R x → w.R y → ¬ G.edge x y))
end CliqueCoverage
-- Bags
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {x y z : V}
  {A B C D P R S T X Y Z : PredV V}
def AllV (V : Type) : PredV V := fun _ => True
def Proper (X Y : PredV V) := Sub X Y ∧ ¬ Sub Y X
def Small (G : Graph V) (k : Nat) (S : PredV V) := Clique G S ∧ size G S ≤ k
def Target (G : Graph V) (k : Nat) (S : PredV V) :=
  Small G k S ∧ ∃ x y, PairMinimal G S x y
def Node (G : Graph V) (k : Nat) (R : PredV V) :=
  ∃ n t, Generated G k n t ∧ t.R = R ∧ Clean t ∧
    Small G k (Boundary G R) ∧ (R = AllV V ∨ 1 ≤ size G (Boundary G R))
def Own (G : Graph V) (k : Nat) (R : PredV V) : PredV V :=
  fun x => R x ∧ ∀ C, Node G k C → Proper C R → ¬ C x
def Bag (G : Graph V) (k : Nat) (R : PredV V) : PredV V :=
  fun x => Own G k R x ∨ Boundary G R x
structure Link (G : Graph V) (k : Nat) (C P : PredV V) : Prop where
  low : Node G k C
  high : Node G k P
  lt : Proper C P
  gap : ∀ D, Node G k D → Proper C D → Proper D P → False
def ClosedSide (G : Graph V) (R : PredV V) : PredV V :=
  fun z => R z ∨ Boundary G R z
def Safe (G : Graph V) (k : Nat) (A : PredV V) :=
  ∀ x y, A x → A y → ∀ S, Small G k S → ¬ S x → ¬ S y → side G S x y
end CliqueCoverage
-- Reduction
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {x y z : V}
  {A B C D P R S T X Y Z : PredV V}
def Eligible (G : Graph V) (k : Nat) (P C : PredV V) :=
  Link G k C P ∧ Sub (Bag G k P) (Boundary G C)
abbrev ChoiceRel (V : Type) := PredV V → PredV V → Prop
structure Policy (G : Graph V) (k : Nat) (pick : ChoiceRel V) : Prop where
  valid : ∀ {P C}, pick P C → Eligible G k P C
  unique : ∀ {P C D}, pick P C → pick P D → C = D
  total : ∀ {P C}, Eligible G k P C → ∃ D, pick P D
noncomputable def policy (G : Graph V) (k : Nat) : ChoiceRel V :=
  fun P C => ∃ h : ∃ D, Eligible G k P D, C = Classical.choose h
variable {pick : ChoiceRel V}
def Retained (G : Graph V) (k : Nat) (pick : ChoiceRel V) (P : PredV V) :=
  Node G k P ∧ ∀ C, ¬ pick P C
def AtomsOut (G : Graph V) (k : Nat) (pick : ChoiceRel V) (A : PredV V) :=
  ∃ P, Retained G k pick P ∧ A = Bag G k P
def Atom (G : Graph V) (k : Nat) (A : PredV V) :=
  Safe G k A ∧ ∀ B, Safe G k B → Sub A B → Sub B A
inductive Ends (pick : ChoiceRel V) : PredV V → PredV V → Prop
  | stop {P : _} (done : ∀ C, ¬ pick P C) : Ends pick P P
  | step {P : _}{C : _}{D : _} (sel : pick P C) (tail : Ends pick C D) : Ends pick P D
def Survives (G : Graph V) (k : Nat) (pick : ChoiceRel V) (S : PredV V) :=
  ∃ C P, Link G k C P ∧ ¬ pick P C ∧ Boundary G C = S
def SeparatorsOut (G : Graph V) (k : Nat) (pick : ChoiceRel V) (S : PredV V) :=
  ∃ C P X Y, Link G k C P ∧ ¬ pick P C ∧ Ends pick C X ∧ Ends pick P Y ∧
    (fun z => Bag G k X z ∧ Bag G k Y z) = S
end CliqueCoverage
-- Charges
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {x y z : V}
  {A B C D P R S T X Y Z : PredV V}
variable {t u w : State V} {a b r o : V} {i j n : Nat} {d : V → Nat}
noncomputable def floorV (_G : Graph V) (d : V → Nat) (Z : PredV V) [Nonempty V] : V :=
  if h : ∃ x, Z x then Classical.choose (minimum Z d h) else
    Classical.choice (inferInstance : Nonempty V)
variable [Nonempty V]
structure Branch (G : Graph V) (k : Nat) (t : State V) (d : V → Nat)
    (u : State V) (i : Nat) : Prop where
  made : ∃ a, high t d i a ∧ u = child G k t d i a
  pos : 0 < i
inductive Raw (G : Graph V) (t : State V) (d : V → Nat) (u : State V)
    (i : Nat) (x : V) : V → Prop
  | own (level : d x = i) (other : ¬ u.same x (floorV G d u.R)) : Raw G t d u i x x
  | deep (highx : high t d (i+1) x) :
      Raw G t d u i x (floorV G d (zone G t d (i+1) x))
noncomputable def shift (t : State V) (o r x : V) :=
  if t.same x o then r else x
abbrev History (V : Type) := List (State V)
inductive Route (G : Graph V) (k : Nat) (start : V) :
    Nat → History V → State V → V → Prop
  | root : Route G k start 0 [] (initial V) start
  | step {n : _}{p : _}{t : _}{o : _}{u : _}{i : _} (prev : Route G k start n p t o) (lt : n < k)
      (v : Valid G t) (can : CanSplit t)
      (h : Branch G k t (select G k t v can).dist u i) :
      Route G k start (n+1) (t::p) u (floorV G (select G k t v can).dist u.R)
variable {start : V} {p q : History V}
inductive Paid (G : Graph V) (k : Nat) (start : V) :
    Nat → History V → State V → V → V → V → Prop
  | root {x : _} (ne : x ≠ start) : Paid G k start 0 [] (initial V) start x x
  | step {n : _}{p : _}{t : _}{o : _}{u : _}{i : _}{x : _}{z : _}{a : _} (prev : Route G k start n p t o) (lt : n < k)
      (v : Valid G t) (can : CanSplit t)
      (h : Branch G k t (select G k t v can).dist u i) (ux : u.R x)
      (bill : Raw G t (select G k t v can).dist u i x z)
      (pay : Paid G k start n p t o (shift t o (select G k t v can).root z) a) :
      Paid G k start (n+1) (t::p) u (floorV G (select G k t v can).dist u.R) x a
def CallPaid (G : Graph V) (k : Nat) (start : V) (n : Nat)
    (p : History V) (u : State V) (b a : V) :=
  ∃ q t o i, ∃ (v : Valid G t) (can : CanSplit t),
    p = t::q ∧ Route G k start n q t o ∧
    Branch G k t (select G k t v can).dist u i ∧
    b = floorV G (select G k t v can).dist u.R ∧
    Paid G k start n q t o (shift t o (select G k t v can).root b) a
def LiveEdge (G : Graph V) (u : State V) (x y : V) :=
  G.edge x y ∧ u.R x ∧ u.R y ∧ ¬ u.same x y
end CliqueCoverage
-- Bounds
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {x y z : V}
  {A B C D P R S T X Y Z : PredV V}
structure BlockOcc (V : Type) where
  path : History V
  state : State V
  base : V
  rep : V
def Separate (a b : BlockOcc V) :=
  ¬ (a.path = b.path ∧ a.state = b.state ∧ a.state.same a.rep b.rep)
variable [Nonempty V] {n : Nat} {start : V}
def Active (G : Graph V) (k : Nat) (start : V) (n : Nat) (a : BlockOcc V) :=
  Route G k start n a.path a.state a.base ∧ a.state.R a.rep
def ExtraPay (G : Graph V) (k : Nat) (start : V) (n : Nat) (a : BlockOcc V) (v : V) :=
  Paid G k start n a.path a.state a.base a.rep v
def BasePay (G : Graph V) (k : Nat) (start : V) (n : Nat) (a : BlockOcc V) (v : V) :=
  a.rep = a.base ∧ CallPaid G k start n a.path a.state a.base v
def BlockPay (G : Graph V) (k : Nat) (start : V) (n : Nat)
    (a : BlockOcc V) (z : Bool × V) :=
  if z.1 then ExtraPay G k start (n+1) a z.2 else
    Active G k start (n+1) a ∧ a.state.same a.rep a.base ∧ CallPaid G k start n a.path a.state a.base z.2
structure EdgeOcc (V : Type) where
  path : History V
  state : State V
  base : V
  ends : V × V
def EdgesAt (G : Graph V) (k : Nat) (start : V) (n : Nat)
    (edges : List (V × V)) (a : EdgeOcc V) :=
  Route G k start n a.path a.state a.base ∧ LiveEdge G a.state a.ends.1 a.ends.2 ∧
    a.ends ∈ edges
structure Layer (G : Graph V) (k : Nat) (start : V) (n : Nat)
    (edges : List (V × V)) where
  blocks : List (BlockOcc V)
  arcs : List (EdgeOcc V)
  separate : blocks.Pairwise Separate
  good : ∀ a, a ∈ blocks → Active G k start n a
  allBlocks : ∀ a, Active G k start n a → ∃ b, b ∈ blocks ∧ ¬ Separate a b
  distinct : arcs.Nodup
  live : ∀ a, a ∈ arcs → EdgesAt G k start n edges a
  allEdges : ∀ a, EdgesAt G k start n edges a → a ∈ arcs
def volume (edges : List (V × V)) (L : ∀ n, Layer G k start n edges) :=
  ((List.range (k+1)).map fun n => (L n).arcs.length + k * (L n).blocks.length).sum
end CliqueCoverage
-- Indexing
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {x y z : V}
  {A B C D P R S T X Y Z : PredV V}
variable [Nonempty V]
end CliqueCoverage
-- Radix
set_option autoImplicit false
namespace CliqueCoverage.RowSort
variable {α : Type} {n : Nat} {xs : List α} {keys : List (α → Nat)}
def fill (f : α → Nat) : List α → Nat → List α
  | [] => fun _ => []
  | x::rest =>
    let t := fill f rest
    let i := f x
    let bucket := x :: t i
    fun j => if j = i then bucket else t j
def pass (n : Nat) (f : α → Nat) (xs : List α) :=
  (List.range n).flatMap (fill f xs)
def Before : List (α → Nat) → α → α → Prop
  | [],_,_ => True
  | f::fs,a,b => f a < f b ∨ (f a = f b ∧ Before fs a b)
def SameKey (fs : List (α → Nat)) (a b : α) := ∀ f, f ∈ fs → f a = f b
def radix (n : Nat) : List (α → Nat) → List α → List α
  | [],xs => xs
  | f::fs,xs => pass n f (radix n fs xs)
def Fits (n : Nat) (keys : List (α → Nat)) (xs : List α) :=
  ∀ a, a ∈ xs → ∀ f, f ∈ keys → f a < n
def same (keys : List (α → Nat)) (a b : α) := keys.all fun f => f a == f b
def compact (keys : List (α → Nat)) : List α → List α
  | [] => []
  | [a] => [a]
  | a::b::rest =>
    let ys := compact keys (b::rest)
    if same keys a b then ys else a::ys
def Faithful (keys : List (α → Nat)) (xs : List α) :=
  ∀ a, a ∈ xs → ∀ b, b ∈ xs → SameKey keys a b → a = b
def uniqueRows (n : Nat) (keys : List (α → Nat)) (xs : List α) :=
  compact keys (radix n keys xs)
end CliqueCoverage.RowSort
-- LaminarCount
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}
noncomputable def cutList {α : Type} (p : α → Prop) (l : List α) := l.filter (fun a => decide (p a))
def Seen (G : Graph V) (k : Nat) (R : PredV V) :=
  ∃ n t, Generated G k n t ∧ t.R = R
end CliqueCoverage
-- Lists
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}
open CliqueCoverage.RowSort
noncomputable def firstID (G : Graph V) (S : PredV V) :=
  G.vertices.findIdx (fun a => decide (S a))
noncomputable def regionKeys (G : Graph V) := [firstID G,size G]
noncomputable def compress (G : Graph V) (rs : List (PredV V)) :=
  uniqueRows (G.vertices.length + 1) (regionKeys G) rs
variable [Nonempty V]
def RawRegion (G : Graph V) (k : Nat) (R : PredV V) :=
  ∃ n t, Generated G k n t ∧ t.R = R ∧ Clean t ∧
    1 ≤ size G (Boundary G R) ∧ size G (Boundary G R) ≤ k
def Catalog (G : Graph V) (k : Nat) (rs : List (PredV V)) :=
  ∀ R, R ∈ rs ↔ RawRegion G k R
noncomputable def treeList (G : Graph V) (rs : List (PredV V)) :=
  AllV V :: cutList (fun R => Clique G (Boundary G R)) (compress G rs)
variable {pick : ChoiceRel V}
noncomputable def survivingRows (G : Graph V) (k : Nat) (pick : ChoiceRel V)
    (rs : List (PredV V)) :=
  (cutList (fun C => ∃ P, Link G k C P ∧ ¬ pick P C) (treeList G rs)).map (Boundary G)
noncomputable def atomRows (G : Graph V) (k : Nat) (pick : ChoiceRel V)
    (rs : List (PredV V)) :=
  (cutList (fun P => ∀ C, ¬ pick P C) (treeList G rs)).map (Bag G k)
noncomputable def symbol (G : Graph V) : Option V → Nat
  | none => 0
  | some x => firstID G (fun y => y = x) + 1
noncomputable def digits (G : Graph V) (k : Nat) :=
  (List.range k).map fun i => fun S : PredV V => symbol G (cutList S G.vertices)[i]?
noncomputable def emit (G : Graph V) (k : Nat) (rows : List (PredV V)) :=
  uniqueRows (G.vertices.length+1) (digits G k) rows
noncomputable def separatorRows (G : Graph V) (k : Nat) (pick : ChoiceRel V)
    (rs : List (PredV V)) := emit G k (survivingRows G k pick rs)
end CliqueCoverage
-- Trace
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}
variable [Nonempty V] {start : V} {edges : List (V × V)} {d : Nat}
def AtBase (a : BlockOcc V) := a.state.same a.base a.rep
noncomputable def calls (l : Layer G k start d edges) := cutList AtBase l.blocks
def rebased (a : BlockOcc V) : BlockOcc V := {a with rep := a.base}
def Passes (G : Graph V) (k : Nat) (a : BlockOcc V) :=
  Clean a.state ∧ 1 ≤ size G (labelUnion G a.state) ∧ size G (labelUnion G a.state) ≤ k
noncomputable def rowsAt (l : Layer G k start d edges) :=
  (cutList (Passes G k) (calls l)).map fun a => a.state.R
noncomputable def logRows (L : ∀ d, Layer G k start d edges) :=
  (List.range k).flatMap (fun i => rowsAt (L (i+1)))
end CliqueCoverage
-- Work
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}
namespace RowSort
variable {α : Type} {n : Nat} {keys : List (α → Nat)} {xs : List α}
def passesCost (n : Nat) : List (α → Nat) → List α → Nat
  | [],_ => 0
  | f::fs,ys =>
    let prev := radix n fs ys
    passesCost n fs ys + prev.length + n + (pass n f prev).length
def compareCost (keys : List (α → Nat)) (a b : α) : Nat :=
  match keys with
  | [] => 0
  | f::fs => 1 + if f a = f b then compareCost fs a b else 0
def scanCost (keys : List (α → Nat)) : List α → Nat
  | [] => 0
  | [_] => 0
  | a::b::rest => compareCost keys a b + scanCost keys (b::rest)
def sortCost (n : Nat) (keys : List (α → Nat)) (xs : List α) :=
  passesCost n keys xs + scanCost keys (radix n keys xs)
end RowSort
noncomputable def refs (G : Graph V) (rs : List (PredV V)) :=
  rs.flatMap (fun R => (cutList (Boundary G R) G.vertices).map fun u => (R,u))
def markOK (G : Graph V) (R : PredV V) (u : V) :=
  ∀ v, Boundary G R v → u ≠ v → G.edge u v
noncomputable def probes (G : Graph V) (rs : List (PredV V)) :=
  ((refs G rs).map (fun ref => size G (Boundary G ref.1))).sum
variable [Nonempty V] {pick : ChoiceRel V}
noncomputable def entries (G : Graph V) (rs : List (PredV V)) := (rs.map (size G)).sum
end CliqueCoverage
-- Ledger
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}
open CliqueCoverage.RowSort
variable [Nonempty V] {start : V} {edges : List (V × V)} {pick : ChoiceRel V}
noncomputable def ledger (pick : ChoiceRel V) (edges : List (V × V))
    (L : ∀ d, Layer G k start d edges) :=
  let rs := logRows L
  let cs := compress G rs
  let rows := survivingRows G k pick rs
  volume edges L +
    sortCost (G.vertices.length + 1) (regionKeys G) rs +
    (refs G cs).length + probes G cs + 2 * edges.length +
    sortCost (G.vertices.length + 1) (digits G k) rows +
    entries G (atomRows G k pick rs) + entries G (separatorRows G k pick rs)
end CliqueCoverage
-- Concrete
set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}
open CliqueCoverage.RowSort
def pad : Option Nat → Nat
  | none => 0
  | some x => x+1
def columns (k : Nat) :=
  (List.range k).map fun i => fun xs : List Nat => pad xs[i]?
def uniqueCuts (n k : Nat) (xs : List (List Nat)) :=
  uniqueRows (n+1) (columns k) xs
noncomputable def rank (l : List V) (x : V) := l.findIdx fun y => decide (y = x)
noncomputable def encode (G : Graph V) (S : PredV V) :=
  (cutList S G.vertices).map (rank G.vertices)
variable [Nonempty V] {start : V} {edges : List (V × V)} {pick : ChoiceRel V}
noncomputable def numberedCuts (G : Graph V) (k : Nat) (pick : ChoiceRel V)
    (rs : List (PredV V)) :=
  uniqueCuts G.vertices.length k ((survivingRows G k pick rs).map (encode G))
end CliqueCoverage
-- UnionDAG
set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
def leaf (x : V) : PredV V := fun y => x = y
def cell (t : State V) (x : V) : PredV V := fun y => t.R y ∧ t.same x y
abbrev Arc (V : Type) := PredV V × PredV V
def wire (b : BlockOcc V) : Arc V := (b.state.R,cell b.state b.rep)
def keep (e : Arc V) := Proper e.2 e.1
variable [Nonempty V] {start : V} {edges : List (V × V)}
abbrev Levels (G : Graph V) (k : Nat) (start : V) (edges : List (V × V)) :=
  ∀ n, Layer G k start n edges
noncomputable def arcs (L : Levels G k start edges) :=
  cutList keep ((List.range (k+1)).flatMap fun j => (L j).blocks.map wire)
inductive Reaches {ι : Type} (es : List (ι × ι)) : ι → ι → Prop
  | refl {A : _} : Reaches es A A
  | arc {A : _}{B : _} : (A,B) ∈ es → Reaches es A B
  | trans {A : _}{B : _}{C : _} : Reaches es A B → Reaches es B C → Reaches es A C
end DAG
end CliqueCoverage
-- Metadata
set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
def joined (xs : List (PredV V)) : PredV V := fun z => ∃ T, T ∈ xs ∧ T z
noncomputable def smallestID (G : Graph V) (xs : List (PredV V)) :=
  (xs.map (firstID G)).foldr min G.vertices.length
variable [Nonempty V] {start : V} {edges : List (V × V)}
noncomputable def parts (l : Layer G k start n edges) (p : History V) (t : State V) :=
  (cutList (fun b => b.path = p ∧ b.state = t) l.blocks).map (fun b => cell t b.rep)
end DAG
end CliqueCoverage
-- Propagation
set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
variable {ι β : Type} [DecidableEq ι] {es : List (ι × ι)} {s u : ι}
def Topological (es : List (ι × ι)) := es.Pairwise (fun e f => e.1 ≠ f.2)
def better (weight : β → Nat) (old candidate : β) :=
  if weight candidate < weight old then candidate else old
def relax (weight : β → Nat) (w : ι → β) (e : ι × ι) : ι → β :=
  fun j => if j = e.2 then better weight (w j) (w e.1) else w j
def sweep (weight : β → Nat) (w : ι → β) (es : List (ι × ι)) :=
  es.foldl (relax weight) w
def Sound (G : Graph V) (k : Nat) (repr : ι → PredV V) (w : ι → PredV V) :=
  ∀ j, Node G k (w j) ∧ Sub (repr j) (w j)
def pushIDs (weights init : List Nat) (arcs : List (Nat × Nat)) (leaves : List Nat) :=
  let endTable := sweep (fun j => weights[j]?.getD 0) (fun i => init[i]?.getD 0) arcs
  leaves.map endTable
end DAG
end CliqueCoverage
-- Owners
set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
variable [Nonempty V] {start : V} {edges : List (V × V)}
open CliqueCoverage.RowSort
noncomputable def priority (G : Graph V) (e : Arc V) := G.vertices.length - size G e.1
noncomputable def schedule (L : Levels G k start edges) :=
  radix (G.vertices.length+1) [priority G] (arcs L)
noncomputable def nodes (L : Levels G k start edges) := treeList G (logRows L)
noncomputable def seed (L : Levels G k start edges) (A : PredV V) : PredV V :=
  if A ∈ nodes L then A else AllV V
noncomputable def owner (L : Levels G k start edges) (x : V) :=
  sweep (size G) (seed L) (schedule L) (leaf x)
noncomputable def builtBag (L : Levels G k start edges) (R : PredV V) : PredV V :=
  fun z => owner L z = R ∨ Boundary G R z
noncomputable def scan (L : Levels G k start edges) (z : PredV V) (xs : List V) :=
  xs.foldl (fun cur v => better (size G) cur (owner L v)) z
noncomputable def parent (L : Levels G k start edges) (C : PredV V) :=
  scan L (AllV V) (cutList (Boundary G C) G.vertices)
end DAG
end CliqueCoverage
-- FirstChoice
set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
variable [Nonempty V] {start : V} {edges : List (V × V)}
def remember {ι : Type} [DecidableEq ι] (dest : ι → ι) (eligible : ι → Bool)
    (w : ι → Option ι) (c : ι) : ι → Option ι :=
  let p := dest c
  if eligible c && (w p).isNone then fun j => if j = p then some c else w j else w
variable {ι : Type} [DecidableEq ι]
noncomputable def children (L : Levels G k start edges) :=
  cutList (fun C => C ≠ AllV V) (nodes L)
noncomputable def test (L : Levels G k start edges) (C : PredV V) : Bool :=
  decide (size G (builtBag L (parent L C)) = size G (Boundary G C))
noncomputable def table (L : Levels G k start edges) :=
  (children L).foldl (remember (parent L) (test L)) (fun _ => none)
noncomputable def chosen (L : Levels G k start edges) : ChoiceRel V :=
  fun P C => table L P = some C
noncomputable def savedCuts (L : Levels G k start edges) :=
  (cutList (fun C => table L (parent L C) ≠ some C) (children L)).map (Boundary G)
noncomputable def savedBags (L : Levels G k start edges) :=
  (cutList (fun P => table L P = none) (nodes L)).map (builtBag L)
end DAG
end CliqueCoverage
-- SweepTags
set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
abbrev Tag (V : Type) := Option (PredV V)
noncomputable def tag (G : Graph V) (t : State V) (x : V) : Tag V :=
  if t.bad x then none else some (label G t x)
def contents (w : V → Tag V) (A : PredV V) : PredV V :=
  fun z => ∃ u, A u ∧ ∃ S, w u = some S ∧ S z
def poisoned (w : V → Tag V) (A : PredV V) := ∃ u, A u ∧ w u = none
def empty (V : Type) : PredV V := fun _ => False
noncomputable def cap (G : Graph V) (k : Nat) (S : PredV V) (fail : Prop) : Tag V :=
  if k < size G S ∨ fail then none else some S
def lower (G : Graph V) (t : State V) (d : V → Nat) (i : Nat) (A : PredV V) : PredV V :=
  fun z => t.R z ∧ d z < i ∧ ∃ u, A u ∧ G.edge u z
noncomputable def aggregate (G : Graph V) (k : Nat) (w : V → Tag V)
    (A E : PredV V) (real : PredV V) :=
  cap G k (fun z => contents w A z ∨ E z)
    (poisoned w A ∨ ∃ z, E z ∧ ¬ real z)
end DAG
end CliqueCoverage
-- Buffer
set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
structure Buffer (V : Type) where
  ids : List V
  count : Nat
  marked : V → Bool
def fresh (V : Type) : Buffer V := ⟨[],0,fun _ => false⟩
def insertID [DecidableEq V] (k : Nat) (b : Buffer V) (x : V) : Option (Buffer V) :=
  if b.marked x then some b
  else if b.count < k then
    some ⟨x::b.ids,b.count+1,fun y => if y = x then true else b.marked y⟩
  else none
def addEvent [DecidableEq V] (k : Nat) : Option (Buffer V) → Option V → Option (Buffer V)
  | some b,some x => insertID k b x
  | _,_ => none
def process [DecidableEq V] (k : Nat) (events : List (Option V)) :=
  events.foldl (addEvent k) (some (fresh V))
def values (events : List (Option V)) : PredV V := fun z => some z ∈ events
def Represents (k : Nat) (events : List (Option V)) (b : Buffer V) :=
  none ∉ events ∧ b.ids.Nodup ∧ b.count = b.ids.length ∧ b.count ≤ k ∧
    (∀ x, b.marked x = true ↔ x ∈ b.ids) ∧ (∀ x, x ∈ b.ids ↔ values events x)
def Correct (G : Graph V) (k : Nat) (es : List (Option V)) : Option (Buffer V) → Prop
  | none => k < size G (values es) ∨ none ∈ es
  | some b => Represents k es b
def readTag : Option (Buffer V) → Tag V
  | none => none
  | some b => some (fun x => x ∈ b.ids)
def Stream (w : V → Tag V) (A E real : PredV V) (es : List (Option V)) :=
  (none ∈ es ↔ poisoned w A ∨ ∃ z, E z ∧ ¬ real z) ∧
  (none ∉ es → ∀ x, values es x ↔ contents w A x ∨ E x)
def labelIDs [DecidableEq V] (k : Nat) (xs : List (Option V)) :=
  (process k xs).map Buffer.ids
end DAG
end CliqueCoverage
-- Regroup
set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
noncomputable def events (G : Graph V) : Tag V → List (Option V)
  | none => [none]
  | some s => (cutList s G.vertices).map some
noncomputable def inheritTag (G : Graph V) (k : Nat) (w : V → Tag V) (A : PredV V) :=
  cap G k (contents w A) (poisoned w A)
noncomputable def notify (t : State V) (y : V) : Option V :=
  if t.real y then some y else none
variable [Nonempty V] {start : V} {edges : List (V × V)}
end DAG
end CliqueCoverage
-- RecordTest
set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
variable [Nonempty V] {start : V} {edges : List (V × V)}
noncomputable def recordEvents (l : Layer G k start n edges) (p : History V) (t : State V) :=
  (parts l p t).flatMap (fun B => events G (inheritTag G k (tag G t) B))
def nonemptyResult (buf : Option (Buffer V)) : Bool :=
  match buf with
  | none => false
  | some b => decide (0 < b.count)
noncomputable def accept (l : Layer G k start n edges) (a : BlockOcc V) :=
  nonemptyResult (process k (recordEvents l a.path a.state))
noncomputable def bufferedRows (L : Levels G k start edges) :=
  (List.range k).flatMap fun i =>
    let l := L (i+1)
    ((calls l).filter (accept l)).map fun b => b.state.R
end DAG
end CliqueCoverage
-- ExtendedCost
set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
variable [Nonempty V] {start : V} {edges : List (V × V)}
open CliqueCoverage.RowSort
noncomputable def tagReads (G : Graph V) (k : Nat) (a : BlockOcc V) :=
  let old := a.path.head?.getD a.state
  2 * (events G (tag G a.state a.rep)).length +
    (events G (inheritTag G k (tag G old) (cell a.state a.rep))).length
noncomputable def tagWork (L : Levels G k start edges) :=
  ((List.range (k+1)).map fun j =>
    ((L j).blocks.map (tagReads G k)).sum + 2 * (L j).arcs.length).sum
noncomputable def blocksTotal (L : Levels G k start edges) :=
  ((List.range (k+1)).map (fun j => (L j).blocks.length)).sum
noncomputable def dagWork (L : Levels G k start edges) :=
  blocksTotal L + passesCost (G.vertices.length+1) [priority G] (arcs L) +
    (schedule L).length + G.vertices.length + (nodes L).length +
    (children L).length + (refs G (children L)).length
noncomputable def extended (L : Levels G k start edges) :=
  ledger (chosen L) edges L + dagWork L + tagWork L
end DAG
end CliqueCoverage
