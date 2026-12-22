import RecordTest
import FirstChoice
import Regroup

set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
variable [Nonempty V] {start : V} {edges : List (V × V)}

open CliqueCoverage.RowSort

-- The original edge is live at the parent when it contributes a
-- lower neighbor event. Charge both directions to allow a full scan.
omit [Nonempty V] in
theorem lower_live (b : BFS G t r d) (tx : t.R x) (level : d x = i)
    (m : lower G t d i (cell t x) y) :
    ∃ z, cell t x z ∧ LiveEdge G t z y := by
  obtain ⟨ty,lo,z,cz,e⟩ := m
  refine ⟨z,cz,e,cz.1,ty,?_⟩
  intro s
  have eq := b.constant x z tx cz.1 cz.2
  have ey := b.constant z y cz.1 ty s
  omega

omit [Nonempty V] in
theorem cap_length (hk : 1 ≤ k) (A : PredV V) (p : Prop) :
    (events G (cap G k A p)).length ≤ k := by
  unfold cap
  split
  · exact hk
  · rename_i no
    simp only [events,List.length_map,cutList,← List.countP_eq_length_filter]
    exact Nat.le_of_not_lt (fun h => no (.inl h))

omit [Nonempty V] in
theorem tag_length (hk : 1 ≤ k) (g : Generated G k n t) (x : V) :
    (events G (tag G t x)).length ≤ k := by
  unfold tag
  split
  · exact hk
  · rename_i ok
    simp only [events,List.length_map,cutList,← List.countP_eq_length_filter]
    exact tag_fits g x ok

-- The same pre-update tag can be scanned for the record test and
-- the current-layer update. Each resulting part also contributes one
-- inherited tag to a union. Count all slots even when a scan stops early.
theorem part_reads (hk : 1 ≤ k) {b : BlockOcc V} (h : Active G k start n b) :
    tagReads G k b ≤ 3*k := by
  have old := tag_length hk h.1.generated b.rep
  have inherited : (events G (inheritTag G k (tag G (b.path.head?.getD b.state))
      (cell b.state b.rep))).length ≤ k := cap_length hk _ _
  simp only [tagReads]
  omega

theorem tag_work_bound (conn : Connected G.edge (AllV V))
    (L : Levels G k start edges) (hk : 1 ≤ k) :
    tagWork L ≤ 4 * (k * edges.length) + 12 * (k*k*G.vertices.length) := by
  let b := 2 * G.vertices.length * (3*k) + 2 * edges.length
  have per : ∀ j, ((L j).blocks.map (tagReads G k)).sum + 2 * (L j).arcs.length ≤ b := by
    intro j
    have v := block_linear conn (L j).separate (L j).good
    have e := edge_bound (G := G) (k := k) (start := start) (n := j)
      edges (L j).distinct (L j).live
    exact Nat.add_le_add (Nat.le_trans
      (sum_cap (tagReads G k) _ _ (fun a m => part_reads hk ((L j).good a m)))
      (Nat.mul_le_mul_right _ v)) (Nat.mul_le_mul_left _ e)
  have tot := sum_cap (fun j => ((L j).blocks.map (tagReads G k)).sum + 2 * (L j).arcs.length)
    (List.range (k+1)) b (fun j _ => per j)
  rw [List.length_range] at tot
  apply Nat.le_trans tot
  apply Nat.le_trans (Nat.mul_le_mul_right b (show k+1 ≤ 2*k by omega))
  unfold b
  rw [Nat.mul_add,Nat.add_comm]
  have a : 2*k*(2*edges.length) = 4*(k*edges.length) := by
    rw [show 4 = 2*2 from rfl]
    ac_rfl
  have c : 2*k*(2*G.vertices.length*(3*k)) = 12*(k*k*G.vertices.length) := by
    rw [show 12 = 2*2*3 from rfl]
    ac_rfl
  rw [a,c]
  exact Nat.le_refl _

theorem block_total_bound (conn : Connected G.edge (AllV V))
    (L : Levels G k start edges) (hk : 1 ≤ k) :
    blocksTotal L ≤ 4 * (G.vertices.length * k) := by
  have h := sum_cap (fun j => (L j).blocks.length) (List.range (k+1))
    (2 * G.vertices.length) (fun j _ => block_linear conn (L j).separate (L j).good)
  rw [List.length_range] at h
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.mul_le_mul_right _ (show k+1 ≤ 2*k by omega))
  rw [show 4 = 2*2 from rfl]
  exact Nat.le_of_eq (by ac_rfl)

theorem arc_linear (conn : Connected G.edge (AllV V))
    (L : Levels G k start edges) (hk : 1 ≤ k) :
    (arcs L).length ≤ 3 * (G.vertices.length * k) := by
  have num := arc_bound conn L
  have a := Nat.le_mul_of_pos_right G.vertices.length hk
  have b := Nat.mul_le_mul_right k (Nat.sub_le G.vertices.length 1)
  rw [show k*(2*(G.vertices.length-1)) = 2*((G.vertices.length-1)*k) by ac_rfl] at num
  omega

-- One visit per component part, one schedule pass, one relaxation
-- per proper arc, one assignment per vertex, a visit per bag and
-- child, and one lookup for each vertex in a child's boundary.
theorem dag_work_bound (conn : Connected G.edge (AllV V))
    (L : Levels G k start edges) (hk : 1 ≤ k) :
    dagWork L ≤ 19 * (G.vertices.length*k) := by
  have nodesLe : (nodes L).length ≤ G.vertices.length := tree_bound conn (log_catalog L)
  have childLe : (children L).length ≤ G.vertices.length :=
    Nat.le_trans (List.length_filter_le _ _) nodesLe
  have boundary : (refs G (children L)).length ≤ G.vertices.length*k := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right k childLe)
    apply ref_bound
    intro T m
    exact ((nodes_iff L T).mp (mem_cut.mp m).1).small.2
  have a := arc_linear conn L hk
  have b := block_total_bound conn L hk
  have n := Nat.le_mul_of_pos_right G.vertices.length hk
  have pos := List.length_pos_of_mem (G.covers start)
  rw [dagWork,pass_cost (keys_fit L),(schedule_spec L).2.1]
  simp only [List.length_cons,List.length_nil]
  omega

theorem extended_bound (conn : Connected G.edge (AllV V))
    (L : Levels G k start edges) (hk : 1 ≤ k) :
    extended L ≤ 8 * (k * edges.length) + 56 * (k*k*G.vertices.length) := by
  have v := ledger_bound conn (first_policy conn L) L hk
  have d := dag_work_bound conn L hk
  have t := tag_work_bound conn L hk
  have h := Nat.le_mul_of_pos_right (G.vertices.length*k) hk
  rw [show G.vertices.length*k*k = k*k*G.vertices.length by ac_rfl] at h
  unfold extended
  omega

theorem checked_reduction (conn : Connected G.edge (AllV V)) (hk : 1 ≤ k)
    (L : Levels G k start edges) :
    let rows := uniqueCuts G.vertices.length k ((savedCuts L).map (encode G))
    rows.Nodup ∧ (∀ row, row ∈ rows ↔ ∃ S, Target G k S ∧ encode G S = row) ∧
    (∀ row, row ∈ rows → row.Pairwise (· < ·)) ∧
    (savedBags L).Nodup ∧ (∀ A, A ∈ savedBags L ↔ Atom G k A) ∧
    extended L ≤ 8*(k*edges.length) + 56*(k*k*G.vertices.length) := by
  obtain ⟨nd,mem,lt,uniq,atoms⟩ := reduction_exact conn L
  exact ⟨nd,mem,lt,uniq,atoms,extended_bound conn L hk⟩

end DAG
end CliqueCoverage

#print axioms CliqueCoverage.DAG.arc_bound
#print axioms CliqueCoverage.DAG.to_leaf
#print axioms CliqueCoverage.DAG.owner_sweep
#print axioms CliqueCoverage.DAG.owner_exact
#print axioms CliqueCoverage.DAG.union_metadata
#print axioms CliqueCoverage.DAG.parent_exact
#print axioms CliqueCoverage.DAG.first_policy
#print axioms CliqueCoverage.DAG.process_correct
#print axioms CliqueCoverage.DAG.level_events
#print axioms CliqueCoverage.DAG.deep_events
#print axioms CliqueCoverage.DAG.regroup
#print axioms CliqueCoverage.DAG.dag_work_bound
#print axioms CliqueCoverage.DAG.tag_work_bound
#print axioms CliqueCoverage.DAG.checked_reduction

#print axioms CliqueCoverage.DAG.buffer_log
