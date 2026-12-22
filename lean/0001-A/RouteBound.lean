import LocalEdges
import WaveProof
namespace CliqueCoverage.Engine
set_option autoImplicit false
open Desc
variable {N q : Nat} {G : Graph (Fin N)}

def load {α : Type} (v : Vector (List α) q) :=
  ((List.finRange q).map fun i => v[i.val].length).sum

theorem load_push {α : Type} (v : Vector (List α) q) (i : Fin q) (x : α) :
    load (push v i x) = load v + 1 := by
  let tail := (List.finRange q).erase i
  have p := List.perm_cons_erase (List.mem_finRange i)
  have eq : tail.map (fun j => (push v i x)[j.val].length) =
      tail.map (fun j => v[j.val].length) := by
    apply List.map_congr_left
    intro j hj
    have diff : i.val ≠ j.val := fun e => (List.nodup_finRange q).not_mem_erase
      (show i ∈ tail by rwa [Fin.ext e])
    simp [push,Vector.getElem_set_ne _ _ diff]
  unfold tail at eq
  unfold load
  rw [sum_perm (p.map (fun j : Fin q => (push v i x)[j.val].length)),
    sum_perm (p.map (fun j : Fin q => v[j.val].length)),List.map_cons,List.map_cons,eq]
  simp only [List.sum_cons,push,Vector.getElem_set_self,List.length_cons]
  omega

theorem load_empty {α : Type} : load (Vector.replicate q ([] : List α)) = 0 := by
  unfold load
  generalize List.finRange q = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,Vector.getElem_replicate]; rfl

variable (R : PredV (Fin N)) [DecidablePred R] (id : Fin N → Fin q)

theorem route_bound (es : List (Edge N)) (s : Stream N q) :
    let p := route R id es s
    load p.adj + load p.boundary ≤ load s.adj + load s.boundary + es.length := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [route]
    apply Nat.le_trans (ih (send R id s x y))
    unfold send
    dsimp only
    split <;> try split <;> try split
    all_goals simp only [load_push,List.length_cons]; omega

theorem project_bound (net : Network G) :
    let p := project R id net
    p.visits = net.rows.length ∧
    slots p.adj (List.finRange q) + load p.boundary ≤ net.rows.length := by
  refine ⟨(projected R id net).2.2,?_⟩
  have le := route_bound R id net.rows (emptyStream N q)
  simp only [emptyStream,load_empty,Nat.zero_add] at le
  exact le

theorem local_bound (net : Local G R) :
    let p := localProject R id net
    p.visits = net.rows.length ∧
    slots p.adj (List.finRange q) + load p.boundary ≤ net.rows.length := by
  refine ⟨(localSpec R id net).2.2,?_⟩
  have le := route_bound R id net.rows (emptyStream N q)
  simp only [emptyStream,load_empty,Nat.zero_add] at le
  exact le
end CliqueCoverage.Engine
