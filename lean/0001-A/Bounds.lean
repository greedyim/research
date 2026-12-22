import Charges
import Reduction

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {x y z : V}
  {A B C D P R S T X Y Z : PredV V}

-- A finite packing lemma. No fixed enumeration of occurrences is needed.
theorem packing {α β : Type} {R : α → α → Prop} {xs : List α}
    (pool : List β) (pay : α → β → Prop) (sep : xs.Pairwise R)
    (funded : ∀ x, x ∈ xs → ∃ b, b ∈ pool ∧ pay x b)
    (apart : ∀ x y b, R x y → pay x b → pay y b → False) :
    xs.length ≤ pool.length := by
  induction xs generalizing pool with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨z,mem,bill⟩ := funded a (by simp)
    have rest : l.length ≤ (pool.erase z).length := by
      apply ih _ tail
      intro b hb
      obtain ⟨v,hv,pv⟩ := funded b (List.mem_cons_of_mem a hb)
      have diff : v ≠ z := by
        intro eq
        subst v
        exact apart a b z (front b hb) bill pv
      exact ⟨v,(List.mem_erase_of_ne diff).mpr hv,pv⟩
    rw [List.length_erase_of_mem mem] at rest
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

variable [Nonempty V] {n : Nat} {start : V}

theorem base_apart (G : Graph V) (k : Nat) (start : V) (n : Nat)
    (a b : BlockOcc V) (v : V) (s : Separate a b)
    (ha : BasePay G k start n a v) (hb : BasePay G k start n b v) : False := by
  obtain ⟨p,t,o⟩ := call_unique ha.2 hb.2
  exact s ⟨p,t,by rw [ha.1,hb.1,← o]; exact a.state.refl _⟩

theorem extra_apart (G : Graph V) (k : Nat) (start : V) (n : Nat)
    (a b : BlockOcc V) (v : V) (s : Separate a b)
    (ha : ExtraPay G k start n a v) (hb : ExtraPay G k start n b v) : False := by
  obtain ⟨p,t,_,same⟩ := paid_unique ha hb
  exact s ⟨p,t,same⟩

-- Counts sum (q_j - 1) over all calls at a fixed depth.
theorem extra_bound {xs : List (BlockOcc V)} (sep : xs.Pairwise Separate)
    (h : ∀ a, a ∈ xs → Active G k start n a ∧ ¬ a.state.same a.rep a.base) :
    xs.length ≤ G.vertices.length - 1 := by
  rw [← List.length_erase_of_mem (G.covers start)]
  apply packing _ (ExtraPay G k start n) sep _ (extra_apart G k start n)
  intro a ha
  obtain ⟨⟨p,rx⟩,nx⟩ := h a ha
  obtain ⟨v,pay⟩ := pay_exists p rx nx
  exact ⟨v,(List.mem_erase_of_ne pay.nonroot).mpr (G.covers v),pay⟩

-- Counts one distinguished block per call at a positive depth.
theorem call_bound {xs : List (BlockOcc V)} (sep : xs.Pairwise Separate)
    (h : ∀ a, a ∈ xs → Active G k start (n+1) a ∧ a.rep = a.base) :
    xs.length ≤ G.vertices.length - 1 := by
  rw [← List.length_erase_of_mem (G.covers start)]
  apply packing _ (BasePay G k start n) sep _ (base_apart G k start n)
  intro a ha
  obtain ⟨⟨p,_⟩,eq⟩ := h a ha
  obtain ⟨v,pay⟩ := call_exists p
  exact ⟨v,(List.mem_erase_of_ne pay.nonroot).mpr (G.covers v),eq,pay⟩

-- The two kinds of receipts use two disjoint copies of the vertex list.
theorem block_bound (conn : Connected G.edge (AllV V)) {xs : List (BlockOcc V)}
    (sep : xs.Pairwise Separate) (h : ∀ a, a ∈ xs → Active G k start (n+1) a) :
    xs.length ≤ 2 * (G.vertices.length - 1) := by
  let vs := G.vertices.erase start
  let pool := vs.map (Prod.mk true) ++ vs.map (Prod.mk false)
  have len : pool.length = 2 * (G.vertices.length - 1) := by
    simp only [pool,vs,List.length_append,List.length_map,List.length_erase_of_mem (G.covers start)]
    omega
  rw [← len]
  apply packing pool (BlockPay G k start n) sep
  · intro a ha
    obtain ⟨p,rx⟩ := h a ha
    by_cases same : a.state.same a.rep a.base
    · obtain ⟨v,pay⟩ := call_exists p
      have mem : v ∈ vs := (List.mem_erase_of_ne pay.nonroot).mpr (G.covers v)
      exact ⟨(false,v),List.mem_append.mpr (.inr (List.mem_map.mpr ⟨v,mem,rfl⟩)),⟨p,rx⟩,same,pay⟩
    · obtain ⟨v,pay⟩ := pay_exists p rx same
      have mem : v ∈ vs := (List.mem_erase_of_ne pay.nonroot).mpr (G.covers v)
      exact ⟨(true,v),List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,mem,rfl⟩)),pay⟩
  · rintro a b ⟨tag,v⟩ s ha hb
    cases tag with
    | true => exact extra_apart G k start (n+1) a b v s ha hb
    | false =>
      simp only [BlockPay,Bool.false_eq_true,ite_false] at ha hb
      obtain ⟨p,t,eq⟩ := call_unique ha.2.2 hb.2.2

      have val := generated_valid conn ha.1.1.generated
      have ra := ha.1.2
      have ro := ha.1.1.base
      have rb : a.state.R b.rep := t.symm ▸ hb.1.2
      have sb : a.state.same b.rep a.base := by rw [t,eq]; exact hb.2.1
      exact s ⟨p,t,val.trans ra ro rb ha.2.1 (val.sym rb ro sb)⟩

theorem root_bound {xs : List (BlockOcc V)} (sep : xs.Pairwise Separate)
    (h : ∀ a, a ∈ xs → Active G k start 0 a) : xs.length ≤ G.vertices.length := by
  let pay : BlockOcc V → V → Prop := fun a z =>
    a.path = [] ∧ a.state = initial V ∧ a.rep = z
  apply packing G.vertices pay sep
  · rintro ⟨p,t,o,x⟩ ha
    have r : Route G k start 0 p t o := (h _ ha).1
    cases r
    exact ⟨x,G.covers x,rfl,rfl,rfl⟩
  · rintro a b z s ⟨pa,ta,ea⟩ ⟨pb,tb,eb⟩
    exact s ⟨pa.trans pb.symm,ta.trans tb.symm,by rw [ta]; exact ea.trans eb.symm⟩

-- Use the same orientation of each original edge throughout the search.
-- Taking the input list with both orientations instead gives the arc bound.
theorem edge_bound (edges : List (V × V)) {xs : List (EdgeOcc V)}
    (sep : xs.Nodup)
    (h : ∀ a, a ∈ xs → Route G k start n a.path a.state a.base ∧
      LiveEdge G a.state a.ends.1 a.ends.2 ∧ a.ends ∈ edges) :
    xs.length ≤ edges.length := by
  let pay : EdgeOcc V → V × V → Prop := fun a e =>
    Route G k start n a.path a.state a.base ∧ LiveEdge G a.state e.1 e.2 ∧ a.ends = e
  apply packing edges pay sep
  · intro a ha
    obtain ⟨r,e,mem⟩ := h a ha
    exact ⟨a.ends,mem,r,e,rfl⟩
  · rintro ⟨p,t,o,a⟩ ⟨q,u,b,c⟩ z diff ⟨r,e,ea⟩ ⟨s,f,ec⟩
    obtain ⟨hp,ht,ho⟩ := edge_unique r s e f
    change p = q at hp
    change t = u at ht
    change o = b at ho
    have ac : a = c := ea.trans ec.symm
    exact diff (by rw [hp,ht,ho,ac])


-- A bound on arbitrary finite packings also yields a complete packing.
omit [Nonempty V] in
theorem complete_list {α : Type} (ok : α → Prop) (diff : α → α → Prop) (limit : Nat)
    (bound : ∀ l : List α, l.Pairwise diff → (∀ a, a ∈ l → ok a) → l.length ≤ limit) :
    ∃ l : List α, l.Pairwise diff ∧ (∀ a, a ∈ l → ok a) ∧
      ∀ a, ok a → ∃ b, b ∈ l ∧ ¬ diff a b := by
  obtain ⟨l,⟨sep,good⟩,best⟩ :=
    minimum (fun l : List α => l.Pairwise diff ∧ (∀ a, a ∈ l → ok a))
      (fun l => limit - l.length) ⟨[],.nil,by simp⟩
  refine ⟨l,sep,good,?_⟩
  intro a ha
  apply Classical.byContradiction
  intro no
  have se : (a::l).Pairwise diff := List.pairwise_cons.mpr
    ⟨fun b hb => Classical.byContradiction (fun bad => no ⟨b,hb,bad⟩),sep⟩
  have go : ∀ b, b ∈ a::l → ok b := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · exact ha
    · exact good b mem
  have u := bound _ se go
  have bad := best (a::l) ⟨se,go⟩
  rw [List.length_cons] at u bad
  omega

theorem block_linear (conn : Connected G.edge (AllV V)) {xs : List (BlockOcc V)}
    (sep : xs.Pairwise Separate) (h : ∀ a, a ∈ xs → Active G k start n a) :
    xs.length ≤ 2 * G.vertices.length := by
  cases n with
  | zero => have b := root_bound sep h; omega
  | succ n => have b := block_bound conn sep h; omega

theorem layer_exists (conn : Connected G.edge (AllV V)) (k : Nat) (start : V)
    (n : Nat) (edges : List (V × V)) : Nonempty (Layer G k start n edges) := by
  obtain ⟨xs,sep,good,all⟩ := complete_list (Active G k start n) Separate
    (2 * G.vertices.length) (fun _ => block_linear conn)
  obtain ⟨ys,nodup,live,full⟩ := complete_list (EdgesAt G k start n edges) (· ≠ ·)
    edges.length (fun _ sep' h => edge_bound (G := G) (k := k) (start := start)
      (n := n) edges sep' h)
  refine ⟨⟨xs,ys,sep,good,all,nodup,live,?_⟩⟩
  intro a ha
  obtain ⟨b,hb,eq⟩ := full a ha
  exact (Classical.byContradiction eq : a = b).symm ▸ hb

-- The charged volume counts one unit per edge and k slots per block.
-- It does not count CPU instructions, memory accesses or postprocessing.
theorem volume_bound (conn : Connected G.edge (AllV V)) (edges : List (V × V))
    (L : ∀ n, Layer G k start n edges) :
    volume edges L ≤ (k+1) * (edges.length + 2 * k * G.vertices.length) := by
  let cost := fun n => (L n).arcs.length + k * (L n).blocks.length
  let cap := edges.length + 2 * k * G.vertices.length
  have per : ∀ n, cost n ≤ cap := by
    intro d
    have e := edge_bound (G := G) (k := k) (start := start) (n := d)
      edges (L d).distinct (L d).live
    have b := Nat.mul_le_mul_left k (block_linear conn (L d).separate (L d).good)
    rw [← Nat.mul_assoc, Nat.mul_comm k 2] at b
    exact Nat.add_le_add e b
  have sum : ∀ ds : List Nat, (ds.map cost).sum ≤ ds.length * cap := by
    intro ds
    induction ds with
    | nil => simp
    | cons d ds ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (per d)
  have h := sum (List.range (k+1))
  rw [List.length_range] at h
  exact h

end CliqueCoverage
#print axioms CliqueCoverage.volume_bound
#print axioms CliqueCoverage.layer_exists
