import Stamped
import WaveProof
namespace CliqueCoverage.Engine.Stamp
set_option autoImplicit false
variable {q i j : Nat} {f : Forest q} {u v : Fin q}

def IsRoot (f : Forest q) (x : Fin q) := (get f x).up = x
def contribution (f : Forest q) (x : Fin q) :=
  if (get f x).up = x then (get f x).weight else 0
def total (f : Forest q) := ((List.finRange q).map (contribution f)).sum

structure Good (f : Forest q) (i : Nat) : Prop where
  sum : total f = q
  bounds : ∀ x, 0 < (get f x).weight ∧ (get f x).weight ≤ q
  parent : ∀ x, ¬IsRoot f x →
    i ≤ (get f x).tag ∧ 2 * (get f x).weight ≤ (get f (get f x).up).weight

@[simp] theorem get_initial (x : Fin q) : get (singletonForest q) x = ⟨x,0,1⟩ := by
  simp [get,singletonForest]

theorem initial (q i : Nat) : Good (singletonForest q) i := by
  constructor
  · have h (xs : List (Fin q)) :
        (xs.map (contribution (singletonForest q))).sum = xs.length := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons,ih,List.length_cons]
        simp [contribution,Nat.add_comm]
    rw [total,h,List.length_finRange]
  · intro x; simp only [get_initial]; have := x.isLt; omega
  · simp [IsRoot]

theorem Good.lower (g : Good f i) (le : j ≤ i) : Good f j :=
  ⟨g.sum,g.bounds,fun x hx =>
    ⟨Nat.le_trans le (g.parent x hx).1,(g.parent x hx).2⟩⟩

@[simp] theorem right (f : Forest q) (i : Nat) (u v : Fin q) :
    get (join f i u v) v = ⟨v,0,(get f u).weight + (get f v).weight⟩ := by
  simp [get,join]

theorem left (f : Forest q) (i : Nat) (ne : u ≠ v) :
    get (join f i u v) u = ⟨v,i,(get f u).weight⟩ := by
  have a : v.val ≠ u.val := fun h => ne (Fin.ext h.symm)
  simp [get,join,Vector.getElem_set_ne _ _ a]

theorem other (f : Forest q) (i : Nat) {x : Fin q} (a : x ≠ u) (b : x ≠ v) :
    get (join f i u v) x = get f x := by
  have p : u.val ≠ x.val := fun h => a (Fin.ext h.symm)
  have r : v.val ≠ x.val := fun h => b (Fin.ext h.symm)
  simp [get,join,Vector.getElem_set_ne _ _ p,Vector.getElem_set_ne _ _ r]

theorem accounting (g : Good f i) (a : IsRoot f u) (b : IsRoot f v) (ne : u ≠ v) :
    total (join f i u v) = q ∧ (get f u).weight + (get f v).weight ≤ q := by
  let xs := List.finRange q
  let ys := (xs.erase u).erase v
  have mv : v ∈ xs.erase u := (List.mem_erase_of_ne ne.symm).mpr (List.mem_finRange v)
  have p : xs.Perm (u :: v :: ys) :=
    (List.perm_cons_erase (List.mem_finRange u)).trans
      (List.Perm.cons u (List.perm_cons_erase mv))
  have eq : ys.map (contribution (join f i u v)) = ys.map (contribution f) := by
    apply List.map_congr_left
    intro x m
    have nu : x ≠ u := by
      rintro rfl
      exact (List.nodup_finRange q).not_mem_erase (List.mem_of_mem_erase m)
    have nv : x ≠ v := by
      rintro rfl
      exact ((List.nodup_finRange q).erase _).not_mem_erase m
    unfold contribution
    rw [other f i nu nv]
  have old := g.sum
  unfold total at old ⊢
  rw [sum_perm (p.map _),List.map_cons,List.map_cons,List.sum_cons,List.sum_cons] at old
  rw [sum_perm (p.map _),List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,eq]
  unfold IsRoot at a b
  simp only [contribution,a,b,left f i ne,right,ite_true,ite_eq_right ne.symm] at old ⊢
  omega

theorem healthy (g : Good f i) (a : IsRoot f u) (b : IsRoot f v) (ne : u ≠ v)
    (small : (get f u).weight ≤ (get f v).weight) : Good (join f i u v) i := by
  obtain ⟨sum,le⟩ := accounting g a b ne
  have grows (x : Fin q) : (get f x).weight ≤ (get (join f i u v) x).weight := by
    by_cases e : x = u
    · rw [e,left f i ne]; exact Nat.le_refl _
    by_cases d : x = v
    · rw [d,right]; exact Nat.le_add_left _ _
    rw [other f i e d]; exact Nat.le_refl _
  refine ⟨sum,fun x => ⟨Nat.lt_of_lt_of_le (g.bounds x).1 (grows x),?_⟩,?_⟩
  · by_cases e : x = u
    · rw [e,left f i ne]; exact (g.bounds u).2
    by_cases d : x = v
    · rw [d,right]; exact le
    rw [other f i e d]; exact (g.bounds x).2
  · intro x hx
    by_cases e : x = u
    · rw [e,left f i ne]; simp only [right]; omega
    by_cases d : x = v
    · exact False.elim (hx (by simp [IsRoot,d]))
    rw [other f i e d]
    have n : ¬ IsRoot f x := by unfold IsRoot at *; rwa [other f i e d] at hx
    exact ⟨(g.parent x n).1,Nat.le_trans (g.parent x n).2 (grows _)⟩

theorem depth (g : Good f i) (x : Fin q) (h : ¬ IsRoot f x) :
    (get f x).weight.log2 < (get f (get f x).up).weight.log2 := by
  apply (Nat.le_log2 (Nat.ne_of_gt (g.bounds _).1)).mpr
  rw [Nat.pow_succ,Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.log2_self_le
    (Nat.ne_of_gt (g.bounds x).1))) (g.parent x h).2

theorem finish (g : Good f i) (j : Nat) (n : Nat) (x : Fin q)
    (room : q.log2 < n + (get f x).weight.log2) :
    let r := climb f j n x
    (IsRoot f r.1 ∨ (get f r.1).tag < j) ∧ 0 < r.2 ∧ r.2 ≤ n ∧
      ∀ m, n ≤ m → climb f j m x = r := by
  induction n generalizing x with
  | zero =>
    have low := (Nat.le_log2 (Nat.ne_of_gt (show 0 < q from
      Nat.lt_of_lt_of_le (g.bounds x).1 (g.bounds x).2))).mpr
      (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt (g.bounds x).1)) (g.bounds x).2)
    omega
  | succ n ih =>
    by_cases halt : (get f x).up = x ∨ (get f x).tag < j
    · simp only [climb,ite_eq_left halt]
      refine ⟨halt,by omega,by omega,?_⟩
      rintro (_|m) le
      · omega
      · simp only [climb,ite_eq_left halt]
    · have inc := depth g x (fun h => halt (.inl h))
      obtain ⟨stop,_,le,more⟩ := ih (get f x).up (by omega)
      simp only [climb,ite_eq_right halt]
      refine ⟨stop,by omega,by omega,?_⟩
      rintro (_|m) hm
      · omega
      · simp only [climb,ite_eq_right halt,more m (by omega)]

theorem bounded (g : Good f i) (j : Nat) (x : Fin q) :
    (IsRoot f (root f j x) ∨ (get f (root f j x)).tag < j) ∧
    0 < (lookup f j x).2 ∧ (lookup f j x).2 ≤ steps q := by
  obtain ⟨h,p,l,_⟩ := finish g j (steps q) x (by unfold steps; omega)
  exact ⟨h,p,l⟩

theorem terminal (g : Good f i) (x : Fin q) : IsRoot f (root f 0 x) :=
  (bounded g 0 x).1.resolve_right (Nat.not_lt_zero _)

theorem root_eq (f : Forest q) (j : Nat) (x : Fin q)
    (hit : IsRoot f x ∨ (get f x).tag < j) : root f j x = x := by
  unfold IsRoot at hit
  simp only [root,lookup,steps,climb,ite_eq_left hit]

theorem advance (g : Good f i) (x : Fin q) (h : ¬ IsRoot f x) :
    root f 0 x = root f 0 (get f x).up := by
  have eq := (finish g 0 (steps q) x (by unfold steps; omega)).2.2.2
    (steps q+1) (by omega)
  have move : ¬ ((get f x).up = x ∨ (get f x).tag < 0) := fun t =>
    h (t.resolve_right (Nat.not_lt_zero _))
  unfold root lookup
  rw [← eq,climb]
  simp only [ite_eq_right move]

theorem current (g : Good f i) (le : j ≤ i) (x : Fin q) :
    root f j x = root f 0 x := by
  suffices ∀ n x, climb f j n x = climb f 0 n x from congrArg Prod.fst (this _ x)
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro y
    have iff : ((get f y).up = y ∨ (get f y).tag < j) ↔ (get f y).up = y := by
      by_cases h : IsRoot f y
      · exact iff_of_true (.inl h) h
      · have := (g.parent y h).1; omega
    simp only [climb,iff,Nat.not_lt_zero,or_false,ih]

-- New parent links preserve all old components.
theorem redirect (g : Good f i) (a : IsRoot f u) (b : IsRoot f v) (ne : u ≠ v)
    (small : (get f u).weight ≤ (get f v).weight) (x : Fin q) :
    root (join f i u v) 0 x = if root f 0 x = u then v else root f 0 x := by
  let t := join f i u v
  have ok := healthy g a b ne small
  have same (n : Nat) (y : Fin q) :
      root t 0 y = root t 0 (climb f 0 n y).1 := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      by_cases h : IsRoot f y
      · unfold IsRoot at h; simp [climb,h]
      · have eq : get t y = get f y :=
          other f i (fun e => h (e.symm ▸ a)) (fun e => h (e.symm ▸ b))
        have no : ¬ IsRoot t y := by unfold IsRoot; rwa [eq]
        have mv := advance (show Good t i from ok) y no
        rw [eq] at mv
        unfold IsRoot at h
        simp only [climb,Nat.not_lt_zero,or_false,ite_eq_right h]
        exact mv.trans (ih _)
  change root t 0 x = _
  rw [show root t 0 x = root t 0 (root f 0 x) from same _ _]
  have hv : IsRoot t v := by simp [IsRoot,t]
  have rv := root_eq t 0 v (.inl hv)
  split
  · rename_i e; rw [e]
    have eu : get t u = ⟨v,i,(get f u).weight⟩ := left _ _ ne
    have hu : ¬ IsRoot t u := by simp [IsRoot,eu,ne.symm]
    exact (advance ok u hu).trans (by rw [show get (join f i u v) u = _ from eu]; exact rv)
  · rename_i d
    by_cases e : root f 0 x = v
    · rw [e]; exact rv
    apply root_eq
    exact .inl (by unfold IsRoot t; rw [other f i d e]; exact terminal g _)

theorem frozen (_g : Good f i) (a : IsRoot f u) (b : IsRoot f v) (ne : u ≠ v)
    (later : i < j) (x : Fin q) : root (join f i u v) j x = root f j x := by
  suffices ∀ n x, climb (join f i u v) j n x = climb f j n x from congrArg Prod.fst (this _ x)
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro y
    unfold IsRoot at a b
    by_cases e : y = u
    · subst y; simp [climb,left f i ne,a,later]
    by_cases d : y = v
    · subst y; simp [climb,b]
    simp only [climb,other f i e d,ih]
end CliqueCoverage.Engine.Stamp
