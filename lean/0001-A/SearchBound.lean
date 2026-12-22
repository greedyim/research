import EdgeBudget
namespace CliqueCoverage.Engine.Cost
set_option autoImplicit false
variable {N : Nat} {G : Graph (Fin N)} {p u : Job G}

theorem single_core (law : LevelLaw N) (k : Nat) (p : Job G) :
    core law k p ≤ 2 * arity p + 6 * extra p + lengthQ p * (3 + 2 * (N.log2+1)) := by
  let b := pack p
  let d := (b.levels k).get
  let f : ∃ r, BFS G p.state r d := (law b p.valid k).imp fun _ h => h.2
  have h := (decision b.ok p.valid k b.seed).2.2.2
  obtain ⟨c,m,w,_⟩ := Stamp.budget (Desc.heights b.view d f) (Desc.arcs b.adj)
  rw [Desc.length_arcs] at c w
  have pos : 0 < b.q := positive p
  have le : b.q ≤ N := width p
  have mono : b.q.log2 ≤ N.log2 :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) le)
  have work := Nat.le_trans w (Nat.mul_le_mul_left _ (show 2 * Stamp.steps b.q ≤
    2 * (N.log2 + 1) by unfold Stamp.steps; omega))
  change _ ≤ 2*b.q + 6*(b.q-1) + slots b.adj (List.finRange b.q) * (3+2*(N.log2+1))
  rw [Nat.mul_add _ 3]
  unfold core
  dsimp only
  unfold d b at c m work h
  unfold b
  omega

theorem sum_const {α : Type} {xs : List α} {f : α → Nat} {b : Nat}
    (h : ∀ a ∈ xs, f a ≤ b) : sumOn xs f ≤ xs.length * b := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    have head := h x List.mem_cons_self
    have tail := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    unfold sumOn at *
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem arity_sum (xs : List (Job G)) : sumOn xs arity = sumOn xs extra + xs.length := by
  unfold sumOn arity extra
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have h := positive a
    omega

theorem core_sum (law : LevelLaw N) (k : Nat) (xs : List (Job G)) :
    sumOn xs (core law k) ≤ 2 * sumOn xs arity + 6 * sumOn xs extra +
      sumOn xs lengthQ * (3+2*(N.log2+1)) := by
  unfold sumOn
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := single_core law k a
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

variable [DecidableRel G.edge] (law : LevelLaw N) (k : Nat)
  (conn : Connected G.edge (fun _ => True)) (s : Fin N)

theorem next_bound (xs : List (Job G)) :
    let ys := xs.flatMap (spawn law k)
    ys.length ≤ sumOn xs extra ∧ sumOn ys extra ≤ sumOn xs extra := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons x xs ih =>
    letI : Nonempty (Fin N) := ⟨x.seed⟩
    have a := children_le law k x
    have b := children_extra law k x
    simp only [sumOn,List.flatMap_cons,List.length_append,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem layer_jobs (n : Nat) :
    let xs := jobs law k conn s n
    xs.length ≤ N ∧ sumOn xs extra ≤ N-1 ∧ (0 < n → xs.length ≤ N-1) := by
  induction n with
  | zero =>
    have b := width (start conn s)
    change 1 ≤ N ∧ extra (start conn s) + 0 ≤ N-1 ∧ (0 < 0 → 1 ≤ N-1)
    unfold extra; have := s.isLt; omega
  | succ n ih =>
    obtain ⟨_,le,_⟩ := ih
    obtain ⟨a,b⟩ := next_bound law k (jobs law k conn s n)
    exact ⟨Nat.le_trans (Nat.le_trans a le) (Nat.sub_le _ _),Nat.le_trans b le,
      fun _ => Nat.le_trans a le⟩

theorem depth_limit (n : Nat) (m : p ∈ jobs law k conn s n) :
    size G p.state.R + n ≤ N := by
  induction n generalizing p with
  | zero =>
    have a := size_bound G p.state.R
    have b := packing (List.finRange N) Eq G.nodup
      (fun x _ => ⟨x,List.mem_finRange x,rfl⟩)
      (fun _ _ _ ne x y => ne (x.trans y.symm))
    rw [List.length_finRange] at b
    exact Nat.le_trans a b
  | succ n ih =>
    obtain ⟨u,mu,mp⟩ := List.mem_flatMap.mp m
    obtain ⟨i,h⟩ := (spawned mp).1
    obtain ⟨r,pick,bfs⟩ := law (pack u) u.valid k
    have drop : size G p.state.R < size G u.state.R := by
      apply strictly (a := r) (X := p.state.R) (Y := u.state.R) (fun _ hx => (h.highAt hx).1) pick.1
      intro hr
      have lo := Nat.lt_of_lt_of_le h.pos (h.highAt hr).2
      exact Nat.ne_of_gt lo ((bfs.zero _ pick.1).mpr (u.state.refl _))
    have := ih mu
    omega

theorem no_jobs (n : Nat) (le : N ≤ n) : jobs law k conn s n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p m
  have a := depth_limit law k conn s n m
  classical
  have b : 0 < size G p.state.R := List.countP_pos_iff.mpr ⟨p.seed,G.covers p.seed,decide_eq_true p.inside⟩
  omega

theorem candidate_schedule (fuel : Nat) (xs : List (Job G)) :
    collectRows law k fuel xs = (expanded law k (fuel+1) xs).filterMap (candidate k) := by
  induction fuel generalizing xs with
  | zero => simp [collectRows,expanded]
  | succ n ih =>
    change xs.filterMap (candidate k) ++ collectRows law k n (xs.flatMap (spawn law k)) =
      (xs ++ expanded law k (n+1) (xs.flatMap (spawn law k))).filterMap (candidate k)
    rw [List.filterMap_append,ih]

theorem accumulate (f : Job G → Nat) (b : Nat)
    (lo : Nat) (cap : ∀ n, lo ≤ n → sumOn (jobs law k conn s n) f ≤ b)
    (n fuel : Nat) (hn : lo ≤ n) :
    sumOn (expanded law k fuel (jobs law k conn s n)) f ≤ min fuel (N-n) * b := by
  induction fuel generalizing n with
  | zero => simp [sumOn,expanded]
  | succ fuel ih =>
    by_cases h : N ≤ n
    · have none (r : Nat) : expanded law k r ([] : List (Job G)) = [] := by
        induction r with
        | zero => rfl
        | succ r ind => simp [expanded,ind]
      rw [no_jobs law k conn s n h,none]
      exact Nat.zero_le _
    · have e : min (fuel+1) (N-n) = min fuel (N-(n+1)) + 1 := by omega
      rw [e,Nat.succ_mul]
      simp only [expanded]
      have a := ih (n+1) (by omega)
      have b' := cap n hn
      change sumOn (expanded law k fuel ((jobs law k conn s n).flatMap (spawn law k))) f ≤ _ at a
      unfold sumOn at a b' ⊢
      rw [List.map_append,List.sum_append]
      omega

theorem layer_core (n : Nat) :
    sumOn (jobs law k conn s n) (core law k) ≤
      10*N + inputSize G * (3 + 2*(N.log2+1)) := by
  let xs := jobs law k conn s n
  have m := core_sum law k xs
  obtain ⟨a,b,_⟩ := layer_jobs law k conn s n
  have l : sumOn xs lengthQ ≤ inputSize G := layer_edges law k conn s n
  have mul := Nat.mul_le_mul_right (3+2*(N.log2+1)) l
  rw [arity_sum] at m
  unfold xs at m mul
  omega

theorem limit (f : Job G → Nat) (b : Nat)
    (cap : ∀ n, sumOn (jobs law k conn s n) f ≤ b) (fuel : Nat) :
    sumOn (expanded law k fuel [start conn s]) f ≤ min fuel N * b := by
  simpa only [Nat.sub_zero,jobs] using accumulate law k conn s f b 0 (fun n _ => cap n) 0 fuel (Nat.le_refl _)

theorem row_cap (n : Nat) :
    sumOn (jobs law k conn s n) localSize ≤ (jobs law k conn s n).length * inputSize G := by
  apply sum_const
  intro p m
  obtain ⟨h,eq⟩ := layer_ready law k conn s n m
  have le := local_le h
  rw [eq] at le
  exact le

theorem total_rows (fuel : Nat) :
    sumOn (expanded law k (fuel+1) [start conn s]) localSize ≤
      inputSize G + min fuel (N-1) * ((N-1) * inputSize G) := by
  have tail := accumulate law k conn s localSize ((N-1) * inputSize G) 1
    (fun n pos => Nat.le_trans (row_cap law k conn s n)
      (Nat.mul_le_mul_right _ ((layer_jobs law k conn s n).2.2 pos))) 1 fuel (Nat.le_refl _)
  have head := row_cap law k conn s 0
  change sumOn [start conn s] localSize ≤ 1 * inputSize G at head
  rw [Nat.one_mul] at head
  change sumOn ([start conn s] ++ expanded law k fuel (jobs law k conn s 1)) localSize ≤ _
  unfold sumOn at head tail ⊢
  rw [List.map_append,List.sum_append]
  exact Nat.add_le_add head tail

end CliqueCoverage.Engine.Cost
