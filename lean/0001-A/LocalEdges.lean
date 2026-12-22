import Routing
namespace CliqueCoverage.Engine
set_option autoImplicit false
open Desc
variable {N q : Nat} {G : Graph (Fin N)}

-- Build one adjacency table before recursion. All children share the table.
structure Sources (G : Graph (Fin N)) where
  out : Vector (List (Fin N)) N
  mem : ∀ x y : Fin N, y ∈ out[x.val] ↔ G.edge x y
  len : ∀ x : Fin N, out[x.val].length = size G (G.edge x)

@[noinline] def sources (G : Graph (Fin N)) [DecidableRel G.edge] : Sources G where
  out := Vector.ofFn fun x => G.vertices.filter fun y => decide (G.edge x y)
  mem x y := by simp [G.covers]
  len x := by
    simp only [Vector.getElem_ofFn,Fin.eta,← List.countP_eq_length_filter,size,tally]
    congr 1
    funext y
    exact congrArg (@decide (G.edge x y)) (Subsingleton.elim _ _)

variable (R : PredV (Fin N)) [DecidablePred R]

noncomputable def volumeAt (G : Graph (Fin N)) :=
  ((G.vertices.filter fun x => decide (R x)).map fun x => size G (G.edge x)).sum

-- A local list includes every edge leaving R, even if its target is inactive.
structure Local (G : Graph (Fin N)) (R : PredV (Fin N)) [DecidablePred R] where
  rows : List (Edge N)
  spec : ∀ x y, (x,y) ∈ rows ↔ R x ∧ G.edge x y
  len : rows.length = volumeAt R G

@[noinline] def selectRows (table : Sources G) : Local G R where
  rows := (G.vertices.filter fun x => decide (R x)).flatMap fun (x : Fin N) =>
    (table.out[x.val]).map fun (y : Fin N) => (x,y)
  spec x y := by simp [G.covers,table.mem]
  len := by
    rw [List.length_flatMap]
    simp [volumeAt,table.len]

variable (id : Fin N → Fin q)

def localProject (net : Local G R) := route R id net.rows (emptyStream N q)

theorem localSpec (net : Local G R) :
    let out := localProject R id net
    (∀ i j : Fin q, j ∈ out.adj[i.val] ↔ i ≠ j ∧
      ∃ x y, R x ∧ R y ∧ id x = i ∧ id y = j ∧ G.edge x y) ∧
    (∀ (i : Fin q) (z : Fin N), z ∈ out.boundary[i.val] ↔
      ¬ R z ∧ ∃ x, R x ∧ id x = i ∧ G.edge x z) ∧
    out.visits = net.rows.length := by
  obtain ⟨a,l,c⟩ := route_spec R id net.rows (emptyStream N q)
  simp only [emptyStream,Vector.getElem_replicate,List.not_mem_nil,false_or,
    Prod.exists,net.spec,Nat.zero_add] at a l c
  refine ⟨?_,?_,c⟩
  · intro i j; unfold localProject emptyStream; rw [a]; grind
  · intro i z; unfold localProject emptyStream; rw [l]; grind
end CliqueCoverage.Engine
