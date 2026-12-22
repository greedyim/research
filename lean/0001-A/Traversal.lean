import Recursive
import ChoiceProof
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N k : Nat} {G : Graph (Fin N)} {t : State (Fin N)}

theorem levelLaw (N : Nat) : LevelLaw N := by
  intro G t f v k
  obtain ⟨⟨r,_,p,b⟩,_⟩ := decision f.ok v k f.seed
  exact ⟨r,p,b⟩

variable [DecidableRel G.edge]

theorem spawn_covers (law : LevelLaw N) (k : Nat) (j : Job G) (i : Nat) (a : Fin N)
    (pos : 0 < i) (ha : high j.state ((pack j).levels k).get i a) :
    ∃ u ∈ spawn law k j, u.state = child G k j.state ((pack j).levels k).get i a := by
  letI : Nonempty (Fin N) := ⟨a⟩
  let d := ((pack j).levels k).get
  obtain ⟨r,_,bfs⟩ := law (pack j) j.valid k
  let Z := zone G j.state d i a
  obtain ⟨fl,eq⟩ := floor_spec bfs ha
  obtain ⟨x,⟨hx,dx⟩,least⟩ := minimum (fun z => Z z ∧ d z = i)
    Fin.val ⟨_,fl,eq⟩
  have rx : j.state.R x := (component_sub x hx).1
  let f : ∃ r, BFS G j.state r d := ⟨r,bfs⟩
  letI := j.active
  let tab := Desc.build (pack j).view d f
  have test : leaderTest G j d tab x = true := by
    unfold leaderTest
    letI := tab.lookup (d x) x
    apply decide_eq_true
    rw [dx]
    refine ⟨pos,?_⟩
    intro y hy dy
    exact least y ⟨⟨hx.1,hx.2.append hy.2⟩,dy⟩
  refine ⟨childJob j k d f tab x rx,?_,?_⟩
  · unfold spawn
    apply List.mem_filterMap.mpr
    refine ⟨x,G.covers x,?_⟩
    rw [dite_eq_left rx,ite_eq_left test]
  · change child G k j.state d (d x) x = child G k j.state d i a
    rw [dx]
    exact zone_same ⟨⟨rx,by omega⟩,.start⟩ hx

theorem execute_run (law : LevelLaw N) (k : Nat)
    (conn : Connected G.edge (fun _ => True)) (s : Fin N) :
    Run G k (seen law k conn s) := by
  refine ⟨⟨Nat.zero_le _,start conn s,List.mem_cons_self,rfl⟩,?_⟩
  rintro n t ⟨_,j,m,rfl⟩ lt _
  obtain ⟨r,p,b⟩ := law (pack j) j.valid k
  refine ⟨r,_,p,b,?_⟩
  intro i a pos ha
  obtain ⟨u,mu,eq⟩ := spawn_covers law k j i a pos ha
  exact ⟨lt,u,List.mem_flatMap.mpr ⟨j,m,mu⟩,eq⟩

theorem in_rows (law : LevelLaw N) (k : Nat)
    (conn : Connected G.edge (fun _ => True)) (s : Fin N)
    (n fuel : Nat) (xs : List (Fin N))
    (hit : xs ∈ collectRows law k fuel (jobs law k conn s n)) :
    xs ∈ collectRows law k (n + fuel) [start conn s] := by
  induction n generalizing fuel with
  | zero => rw [Nat.zero_add]; exact hit
  | succ n ih =>
    rw [Nat.succ_add]
    apply ih (fuel+1)
    exact List.mem_append_right _ hit

theorem emitted (law : LevelLaw N) (conn : Connected G.edge (fun _ => True))
    (s : Fin N) {S X : PredV (Fin N)} (rec' : Recorded G k (seen law k conn s) S X) :
    ∃ xs ∈ candidates law k conn s, ∀ y, y ∈ xs ↔ S y := by
  obtain ⟨n,u,⟨le,j,m,rfl⟩,_,_,clean,eq,⟨z,sz⟩,sm⟩ := rec'
  letI := j.active
  letI : DecidablePred (Boundary G j.state.R) := fun _ => by unfold Boundary; infer_instance
  let xs := G.vertices.filter fun x => decide (Boundary G j.state.R x)
  have mem (x) : x ∈ xs ↔ S x := by simp [xs,G.covers,eq]
  have len : xs.length ≤ k := by
    have e : S = Boundary G j.state.R := funext fun x => propext (eq x).symm
    rw [e,← cardinal_eq] at sm
    simpa only [cardinal,List.countP_eq_length_filter] using sm
  have hit : candidate k j = some xs := by
    unfold candidate
    rw [ite_eq_left ⟨clean,List.length_pos_of_mem ((mem z).mpr sz),len⟩]
  refine ⟨xs,?_,mem⟩
  have h : xs ∈ collectRows law k (k-n) (jobs law k conn s n) := by
    have a : xs ∈ (jobs law k conn s n).filterMap (candidate k) := List.mem_filterMap.mpr ⟨j,m,hit⟩
    cases k-n with
    | zero => exact a
    | succ => exact List.mem_append_left _ a
  have res := in_rows law k conn s n (k-n) xs h
  rw [Nat.add_sub_of_le le] at res
  exact res

theorem all_candidates (conn : Connected G.edge (fun _ => True)) (s : Fin N)
    {S : PredV (Fin N)} {x y : Fin N} (c : Clique G S) (non : ∃ z, S z)
    (sk : size G S ≤ k) (minimal : PairMinimal G S x y) :
    ∃ xs ∈ candidates (levelLaw N) k conn s, ∀ z, z ∈ xs ↔ S z := by
  have pair := pair_coverage (execute_run (levelLaw N) k conn s) c non sk
    (side_full minimal) (side_full minimal.swap)
    (fun _ xz yz => minimal.cut ⟨minimal.left, xz.2.append yz.2.back⟩)
  exact pair.elim (emitted _ conn s) (emitted _ conn s)

end CliqueCoverage.Engine
