import Descending
namespace CliqueCoverage.Engine
set_option autoImplicit false
open Desc
variable {N q : Nat} {G : Graph (Fin N)}

structure Network (G : Graph (Fin N)) where
  rows : List (Edge N)
  spec : ∀ x y, (x,y) ∈ rows ↔ G.edge x y

@[noinline] def network (G : Graph (Fin N)) [DecidableRel G.edge] : Network G where
  rows := G.vertices.flatMap fun x => (G.vertices.filter fun y => decide (G.edge x y)).map
    fun y => (x,y)
  spec x y := by simp [G.covers]

structure Stream (N q : Nat) where
  adj : Adj q
  boundary : Vector (List (Fin N)) q
  visits : Nat

def emptyStream (N q : Nat) : Stream N q :=
  ⟨Vector.replicate q [],Vector.replicate q [],0⟩

def push {α : Type} (v : Vector (List α) q) (i : Fin q) (x : α) :=
  v.set i.val (x :: v[i.val])

variable (R : PredV (Fin N)) [DecidablePred R] (id : Fin N → Fin q)

def send (s : Stream N q) (x y : Fin N) : Stream N q :=
  let t := {s with visits := s.visits+1}
  if R x then
    if R y then
      if id x = id y then t else {t with adj := push s.adj (id x) (id y)}
    else {t with boundary := push s.boundary (id x) y}
  else t

def route : List (Edge N) → Stream N q → Stream N q
  | [], s => s
  | (x,y)::xs, s => route xs (send R id s x y)

def project (net : Network G) := route R id net.rows (emptyStream N q)

theorem push_mem {α : Type} (v : Vector (List α) q) (i j : Fin q) (x y : α) :
    y ∈ (push v i x)[j.val] ↔ y ∈ v[j.val] ∨ (i = j ∧ x = y) := by
  unfold push
  rw [Vector.getElem_set]
  by_cases e : i = j
  · subst i; simp [or_comm,eq_comm]
  · simp [e,show i.val ≠ j.val from fun h => e (Fin.ext h)]

theorem send_adj (s : Stream N q) (x y : Fin N) (i j : Fin q) :
    j ∈ (send R id s x y).adj[i.val] ↔ j ∈ s.adj[i.val] ∨
      R x ∧ R y ∧ id x = i ∧ id y = j ∧ i ≠ j := by
  unfold send
  dsimp only
  split <;> try split <;> try split
  all_goals simp only [push_mem]; grind

theorem send_label (s : Stream N q) (x y : Fin N) (i : Fin q) (z : Fin N) :
    z ∈ (send R id s x y).boundary[i.val] ↔ z ∈ s.boundary[i.val] ∨
      R x ∧ ¬ R y ∧ id x = i ∧ y = z := by
  unfold send
  dsimp only
  split <;> try split <;> try split
  all_goals simp only [push_mem]; grind

theorem route_spec (es : List (Edge N)) (s : Stream N q) :
    let out := route R id es s
    (∀ i j : Fin q, j ∈ out.adj[i.val] ↔ j ∈ s.adj[i.val] ∨
      ∃ e ∈ es, R e.1 ∧ R e.2 ∧ id e.1 = i ∧ id e.2 = j ∧ i ≠ j) ∧
    (∀ (i : Fin q) (z : Fin N), z ∈ out.boundary[i.val] ↔ z ∈ s.boundary[i.val] ∨
      ∃ e ∈ es, R e.1 ∧ ¬ R e.2 ∧ id e.1 = i ∧ e.2 = z) ∧
    out.visits = s.visits + es.length := by
  induction es generalizing s with
  | nil => simp [route]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hadj,hl,c⟩ := ih (send R id s x y)
    rw [route]
    dsimp only
    constructor
    · intro i j; rw [hadj,send_adj]; simp [or_assoc]
    constructor
    · intro i z; rw [hl,send_label]; simp [or_assoc]
    · rw [c,List.length_cons]; unfold send; dsimp only; split <;> try split <;> try split
      all_goals dsimp only; omega

theorem projected (net : Network G) :
    let out := project R id net
    (∀ i j : Fin q, j ∈ out.adj[i.val] ↔ i ≠ j ∧
      ∃ x y, R x ∧ R y ∧ id x = i ∧ id y = j ∧ G.edge x y) ∧
    (∀ (i : Fin q) (z : Fin N), z ∈ out.boundary[i.val] ↔
      ¬ R z ∧ ∃ x, R x ∧ id x = i ∧ G.edge x z) ∧
    out.visits = net.rows.length := by
  obtain ⟨a,l,c⟩ := route_spec R id net.rows (emptyStream N q)
  simp only [emptyStream,Vector.getElem_replicate,List.not_mem_nil,false_or,
    Prod.exists,net.spec,Nat.zero_add] at a l c
  refine ⟨?_,?_,c⟩
  · intro i j; unfold project emptyStream; rw [a]; grind
  · intro i z; unfold project emptyStream; rw [l]; grind
end CliqueCoverage.Engine
