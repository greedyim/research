import Std

/- The external statement uses vertex cuts, with no reference to the search. -/
namespace Paper
open Classical
variable {V : Type}

structure Edges (e : V → V → Prop) where
  rows : List (V × V)
  unique : rows.Nodup
  oriented : ∀ x y, (x,y) ∈ rows → (y,x) ∉ rows
  complete : ∀ x y, e x y ↔ (x,y) ∈ rows ∨ (y,x) ∈ rows

def Cut (e : V → V → Prop) (S : V → Prop) (x y : V) :=
  ¬ S x ∧ ¬ S y ∧ ∃ A : V → Prop, A x ∧ ¬ A y ∧
    ∀ u v, A u → ¬ S u → ¬ S v → e u v → A v

def Bounded (vs : List V) (e : V → V → Prop) (k : Nat) (S : V → Prop) :=
  (∀ x y, S x → S y → x ≠ y → e x y) ∧
  (vs.filter fun x => decide (S x)).length ≤ k

def Target (vs : List V) (e : V → V → Prop) (k : Nat) (S : V → Prop) :=
  Bounded vs e k S ∧ (∃ z, S z) ∧ ∃ x y, Cut e S x y ∧
    ∀ T : V → Prop, (∀ z, T z → S z) → (¬ ∀ z, S z → T z) → ¬ Cut e T x y

def Inseparable (vs : List V) (e : V → V → Prop) (k : Nat) (A : V → Prop) :=
  ∀ x y, A x → A y → ∀ S, Bounded vs e k S → ¬ Cut e S x y

def Atom (vs : List V) (e : V → V → Prop) (k : Nat) (A : V → Prop) :=
  Inseparable vs e k A ∧ ∀ B, Inseparable vs e k B →
    (∀ z, A z → B z) → ∀ z, B z → A z

-- Executable canonicalization, returning the result and the number of key comparisons.
def insertID (a : Nat) : List Nat → List Nat × Nat
  | [] => ([a], 0)
  | b :: bs => if a ≤ b then (a :: b :: bs, 1) else
      let p := insertID a bs
      (b :: p.1, p.2 + 1)

def orderIDs : List Nat → List Nat × Nat
  | [] => ([], 0)
  | x :: xs =>
    let tail := orderIDs xs
    let p := insertID x tail.1
    (p.1, p.2 + tail.2)

def comparisons (rows : List (List Nat)) := (rows.map fun r => (orderIDs r).2).sum
inductive Reordered : List (List Nat) → List (List Nat) → Prop
  | nil : Reordered [] []
  | cons {a b as bs} : List.Perm a b → Reordered as bs → Reordered (a :: as) (b :: bs)
end Paper
