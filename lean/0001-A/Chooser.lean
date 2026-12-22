import Frontier

namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N q : Nat}
abbrev Labels (N q : Nat) := Vector (Option (List (Fin N))) q
def row (l : Labels N q) (x : Fin q) := l[x.val].getD []

-- None is a forbidden label. Representatives are not used at runtime.
structure Encodes {G : Graph (Fin N)} {t : State (Fin N)} {a : Adj q}
    (b : Layout G t a) (l : Labels N q) : Prop where
  forbidden : ∀ i : Fin q, l[i.val] = none ↔ t.bad (b.rep i)
  unique : ∀ i, (row l i).Nodup
  exactRow : ∀ x, t.R x → l[(b.id x).val] ≠ none →
    ∀ y, y ∈ row l (b.id x) ↔ label G t x y

def paint (bit : Bool) : List (Fin N) → Vector Bool N → Vector Bool N
  | [], buf => buf
  | x::xs, buf => paint bit xs (buf.set x.val bit)

theorem painted (bit : Bool) (xs : List (Fin N)) (buf : Vector Bool N) (y : Fin N) :
    (paint bit xs buf)[y.val] = if y ∈ xs then bit else buf[y.val] := by
  induction xs generalizing buf with
  | nil => simp [paint]
  | cons x xs ih =>
    rw [paint,ih,Vector.getElem_set]
    by_cases h : y = x
    · subst y; simp
    · have ne : x.val ≠ y.val := fun g => h (Fin.ext g.symm)
      simp [h,ne]

def covered (buf : Vector Bool N) (xs : List (Fin N)) :=
  xs.all fun x => buf[x.val]

def best (score : Fin q → Nat) : List (Fin q) → Fin q → Fin q
  | [], r => r
  | x::xs, r => best score xs (if score x < score r then x else r)

def biggest (l : Labels N q) (seed : Fin q) :=
  best (fun i => N - (row l i).length) (List.finRange q) seed

def nearKey (l : Labels N q) (buf : Vector Bool N) (p : Fin q) (w : Wave q) (i : Fin q) :=
  if (row l i).length = (row l p).length ∧ covered buf (row l i) = true
  then distance w i else distance w p + 1

structure Choice (N q : Nat) where
  root : Fin q
  scratch : Vector Bool N
  visits : Nat

def choose (k : Nat) (a : Adj q) (l : Labels N q) (seed : Fin q)
    (blank : Vector Bool N) : Choice N q :=
  match (List.finRange q).find? (fun x => l[x.val].isNone) with
  | some x => ⟨x, blank, 0⟩
  | none =>
    let p := biggest l seed
    if (row l p).length = k then ⟨p, blank, 0⟩ else
    let buf := paint true (row l p) blank
    match (List.finRange q).find? (fun x => !covered buf (row l x)) with
    | none => ⟨p, paint false (row l p) buf, 0⟩
    | some x =>
      let w := bfs a x
      let r := best (nearKey l buf p w) (List.finRange q) p
      ⟨r, paint false (row l p) buf, w.visits⟩

structure Output (N q : Nat) where
  root : Fin q
  scratch : Vector Bool N
  wave : Wave q
  visits : Nat

def decideCall (k : Nat) (a : Adj q) (l : Labels N q) (seed : Fin q)
    (blank : Vector Bool N) : Output N q :=
  let c := choose k a l seed blank
  let s := bfs a c.root
  ⟨c.root,c.scratch,s,c.visits + s.visits⟩

end CliqueCoverage.Engine
