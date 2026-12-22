import LaminarCount
import Radix

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}

open CliqueCoverage.RowSort

theorem first_mem (G : Graph V) (non : ∃ x, S x) :
    ∃ x, G.vertices[firstID G S]? = some x ∧ S x := by
  obtain ⟨a,ha⟩ := non
  have lt : firstID G S < G.vertices.length :=
    List.findIdx_lt_length_of_exists ⟨a,G.covers a,decide_eq_true ha⟩
  exact ⟨_,List.getElem?_eq_some_iff.mpr ⟨lt,rfl⟩,
    of_decide_eq_true (List.findIdx_getElem (w := lt) (p := fun a => decide (S a)))⟩

variable [Nonempty V]

theorem region_fits (seen : ∀ R, R ∈ rs → Seen G k R) :
    Fits (G.vertices.length+1) (regionKeys G) rs := by
  intro T ht f hf
  simp only [regionKeys,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · obtain ⟨x,hx,_⟩ := first_mem G (seen T ht).nonempty
    have lt := (List.getElem?_eq_some_iff.mp hx).choose
    omega
  · exact Nat.lt_succ_of_le (size_bound G T)

theorem compression (seen : ∀ R, R ∈ rs → Seen G k R) :
    (∀ R, R ∈ compress G rs ↔ R ∈ rs) ∧ (compress G rs).Nodup ∧
    (compress G rs).length + 1 ≤ 2 * G.vertices.length := by
  have fits := region_fits seen
  have inj : Faithful (regionKeys G) rs := by
    intro T ht U hu h
    obtain ⟨x,hx,tx⟩ := first_mem G (seen T ht).nonempty
    obtain ⟨y,hy,uy⟩ := first_mem G (seen U hu).nonempty
    rw [h (firstID G) List.mem_cons_self,hy] at hx
    cases hx
    have eq := h (size G) (by simp [regionKeys])
    obtain ⟨_,_,p,rfl⟩ := seen T ht
    obtain ⟨_,_,q,rfl⟩ := seen U hu
    exact region_key p q tx uy eq
  obtain ⟨mem,nd,_⟩ := unique_spec fits inj
  exact ⟨mem,nd,generated_count nd (fun R h => seen R ((mem R).mp h))⟩

-- One complete list of candidate regions before clique filtering.
-- Repetitions and arbitrary ordering are allowed.
omit [Nonempty V] in
theorem Catalog.seen (cat : Catalog G k rs) (R : PredV V) (m : R ∈ rs) : Seen G k R := by
  obtain ⟨n,t,g,eq,_⟩ := (cat R).mp m
  exact ⟨n,t,g,eq⟩

theorem tree_spec (cat : Catalog G k rs) :
    (∀ R, R ∈ treeList G rs ↔ Node G k R) ∧ (treeList G rs).Nodup := by
  obtain ⟨mem,nd,_⟩ := compression cat.seen
  unfold treeList
  constructor
  · intro T
    rw [List.mem_cons,mem_cut,mem,cat]
    constructor
    · rintro (rfl | ⟨⟨n,t,g,eq,c,a,b⟩,cl⟩)
      · exact root_node G k
      exact ⟨n,t,g,eq,c,⟨cl,b⟩,.inr a⟩
    · rintro ⟨n,t,g,eq,c,⟨cl,b⟩,a | a⟩
      · exact .inl a
      exact .inr ⟨⟨n,t,g,eq,c,a,b⟩,cl⟩
  · refine List.nodup_cons.mpr ⟨?_,cut_nd _ nd⟩
    rw [mem_cut,mem,cat]
    rintro ⟨⟨_,_,_,_,_,pos,_⟩,_⟩
    have zero : size G (Boundary G (AllV V)) = 0 :=
      List.countP_eq_zero.mpr fun _ _ h => (of_decide_eq_true h).1 trivial
    omega

variable {pick : ChoiceRel V}

theorem survivors_spec (conn : Connected G.edge (AllV V)) (pol : Policy G k pick)
    (cat : Catalog G k rs) (S : PredV V) :
    S ∈ survivingRows G k pick rs ↔ Target G k S := by
  rw [← surviving_exact conn pol S,survivingRows,List.mem_map]
  constructor
  · rintro ⟨C,h,e⟩
    obtain ⟨_,P,l,free⟩ := mem_cut.mp h
    exact ⟨C,P,l,free,e⟩
  · rintro ⟨C,P,l,free,e⟩
    exact ⟨C,mem_cut.mpr ⟨((tree_spec cat).1 C).mpr l.low,P,l,free⟩,e⟩

theorem atoms_list (conn : Connected G.edge (AllV V)) (pol : Policy G k pick)
    (cat : Catalog G k rs) :
    (∀ A, A ∈ atomRows G k pick rs ↔ Atom G k A) ∧ (atomRows G k pick rs).Nodup := by
  obtain ⟨mem,nd⟩ := tree_spec cat
  have occ : ∀ P, P ∈ cutList (fun P => ∀ C, ¬ pick P C) (treeList G rs) ↔
      Retained G k pick P := by
    intro P
    rw [mem_cut,mem]
    exact Iff.rfl
  unfold atomRows
  constructor
  · intro T
    rw [List.mem_map,← atoms_exact conn pol]
    exact ⟨fun ⟨P,h,e⟩ => ⟨P,(occ P).mp h,e.symm⟩,fun ⟨P,h,e⟩ => ⟨P,(occ P).mpr h,e.symm⟩⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (cut_nd _ nd)
    intro P C pm cm diff eq
    have p := (occ P).mp pm
    have c := (occ C).mp cm
    have le : Sub (Bag G k P) (Bag G k C) := by rw [eq]; exact subset_self
    rcases bag_inclusion conn p.1 c.1 le with h | ⟨_,e⟩
    · exact diff h.symm
    obtain ⟨D,sel⟩ := pol.total e
    exact p.2 D sel

-- Canonical order follows the enumeration of G.vertices. Zero denotes
-- padding. Each actual vertex occupies a digit in 1,...,n.
omit [Nonempty V] in
theorem symbol_spec (G : Graph V) (x : V) :
    G.vertices[firstID G (fun y => y = x)]? = some x := by
  obtain ⟨z,h,e⟩ := first_mem G (show ∃ y, y = x from ⟨x,rfl⟩)
  exact e ▸ h

omit [Nonempty V] in
theorem symbol_injective {a b : Option V} (h : symbol G a = symbol G b) : a = b := by
  cases a <;> cases b <;> simp [symbol] at *
  rename_i x y
  have e := symbol_spec G x
  rw [h,symbol_spec] at e
  exact (Option.some.inj e).symm

omit [Nonempty V] in
theorem digits_fit :
    Fits (G.vertices.length+1) (digits G k) rs := by
  intro T _ f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  change symbol G (cutList T G.vertices)[i]? < G.vertices.length + 1
  cases (cutList T G.vertices)[i]? with
  | none => exact Nat.succ_pos _
  | some x =>
    have lt := (List.getElem?_eq_some_iff.mp (symbol_spec G x)).choose
    exact Nat.succ_lt_succ lt

omit [Nonempty V] in
theorem emit_spec (bound : ∀ T, T ∈ rs → size G T ≤ k) :
    (∀ T, T ∈ emit G k rs ↔ T ∈ rs) ∧ (emit G k rs).Nodup ∧
    (emit G k rs).length ≤ rs.length := by
  have fits := digits_fit (G := G) (k := k) (rs := rs)
  have inj : Faithful (digits G k) rs := by
    intro T mt U mu eq
    have len : ∀ D, D ∈ rs → (cutList D G.vertices).length ≤ k := by
      intro D m
      rw [cutList,← List.countP_eq_length_filter]
      exact bound D m
    have e : cutList T G.vertices = cutList U G.vertices := by
      apply List.ext_getElem?
      intro i
      by_cases lt : i < k
      · apply symbol_injective (G := G)
        exact eq _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩)
      have ki := Nat.le_of_not_lt lt
      rw [List.getElem?_eq_none (Nat.le_trans (len T mt) ki),
        List.getElem?_eq_none (Nat.le_trans (len U mu) ki)]
    funext x
    apply propext
    have h := congrArg (fun l => x ∈ l) e
    simpa only [mem_cut,G.covers,true_and] using Iff.of_eq h
  exact unique_spec fits inj

theorem lists_exact (conn : Connected G.edge (AllV V)) (pol : Policy G k pick)
    (cat : Catalog G k rs) :
    (∀ S, S ∈ separatorRows G k pick rs ↔ Target G k S) ∧
    (separatorRows G k pick rs).Nodup ∧
    (∀ A, A ∈ atomRows G k pick rs ↔ Atom G k A) ∧ (atomRows G k pick rs).Nodup := by
  have spec := survivors_spec conn pol cat
  obtain ⟨mem,nd,_⟩ := emit_spec (G := G) (k := k)
    (fun T h => ((spec T).mp h).1.2)
  exact ⟨fun T => (mem T).trans (spec T),nd,atoms_list conn pol cat⟩

end CliqueCoverage
