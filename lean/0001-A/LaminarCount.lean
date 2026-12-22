import Indexing

set_option autoImplicit false
namespace CliqueCoverage
open Classical
variable {V : Type} {G : Graph V} {k : Nat} {A B R S X : PredV V}
  {rs : List (PredV V)}

theorem mem_cut {α : Type} {p : α → Prop} {a : α} {l : List α} :
    a ∈ cutList p l ↔ a ∈ l ∧ p a := by simp [cutList]

theorem split_length {α : Type} (p : α → Prop) (l : List α) :
    l.length = (cutList p l).length + (cutList (fun x => ¬ p x) l).length := by
  simpa [cutList,List.countP_eq_length_filter] using List.length_eq_countP_add_countP
    (l := l) (fun x => decide (p x))

theorem cut_nd {α : Type} (p : α → Prop) {l : List α} (nd : l.Nodup) :
    (cutList p l).Nodup := List.Pairwise.filter _ nd

theorem size_pos (G : Graph V) (h : ∃ a, X a) : 0 < size G X := by
  obtain ⟨a,xa⟩ := h
  exact List.countP_pos_iff.mpr ⟨a,G.covers a,decide_eq_true xa⟩

theorem size_split (G : Graph V) (le : Sub A X) :
    size G X = size G A + size G (fun z => X z ∧ ¬ A z) := by
  unfold size tally
  induction G.vertices with
  | nil => rfl
  | cons z l ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    simp only [decide_eq_true_eq]
    by_cases az : A z
    · simp [az,le z az,ih]; omega
    · by_cases xz : X z <;> simp [az,xz,ih] <;> omega

theorem Seen.nonempty [Nonempty V] (s : Seen G k A) : ∃ a, A a := by
  obtain ⟨_,_,g,rfl⟩ := s
  cases g with
  | start => exact ⟨Classical.choice (inferInstance : Nonempty V),trivial⟩
  | @next _ _ _ a _ _ _ _ _ h => exact ⟨a,h,.start⟩

theorem Seen.order (s : Seen G k A) (t : Seen G k B) : Sub A B ∨ Sub B A ∨ Apart A B := by
  obtain ⟨_,_,g,rfl⟩ := s
  obtain ⟨_,_,h,rfl⟩ := t
  exact laminar g h

-- Choose a maximal strict member A. Every other strict member is
-- contained in A or disjoint from it. Count X itself at most once.
theorem laminar_count [Nonempty V] (G : Graph V) (k : Nat)
    (non : ∃ x, X x) (nd : rs.Nodup) (good : ∀ R, R ∈ rs → Seen G k R ∧ Sub R X) :
    rs.length + 1 ≤ 2 * size G X := by
  generalize sz : size G X = n
  induction n using Nat.strongRecOn generalizing X rs with
  | ind n ih =>
    let sub := cutList (fun R => R ≠ X) rs
    have small : rs.length ≤ sub.length + 1 := by
      have count := split_length (fun R => R ≠ X) rs
      let top := cutList (fun R => ¬ R ≠ X) rs
      have one : top.length ≤ [X].length := by
        apply packing [X] (fun A B => A = B) (cut_nd _ nd)
        · intro R h
          exact ⟨X,List.mem_cons_self,Classical.byContradiction (mem_cut.mp h).2⟩
        · exact fun _ _ _ ne a b => ne (a.trans b.symm)
      change rs.length = sub.length + top.length at count
      change top.length ≤ 1 at one
      omega
    by_cases has : ∃ R, R ∈ sub
    · obtain ⟨A,ma,best⟩ := minimum (fun R => R ∈ sub)
        (fun R => G.vertices.length - size G R) has
      obtain ⟨mem,ne⟩ := mem_cut.mp ma
      obtain ⟨sa,ax⟩ := good A mem
      have lt : size G A < size G X :=
        Proper.lt ⟨ax,fun xa => ne (ax.eq xa)⟩ G
      let B := fun x => X x ∧ ¬ A x
      have bn : ∃ x, B x := Classical.byContradiction fun no =>
        ne (ax.eq (fun z xz => Classical.byContradiction fun az => no ⟨z,xz,az⟩))
      have eq : size G X = size G A + size G B := size_split G ax
      have pos := size_pos G sa.nonempty
      have subnd : sub.Nodup := cut_nd _ nd
      have left := ih (size G A) (by omega) sa.nonempty
        (cut_nd (fun R => Sub R A) subnd)
        (fun R h => ⟨(good R (mem_cut.mp (mem_cut.mp h).1).1).1,(mem_cut.mp h).2⟩) rfl
      have right : (cutList (fun R => ¬ Sub R A) sub).length + 1 ≤ 2 * size G B := by
        refine ih (size G B) (by omega) bn (cut_nd _ subnd) ?_ rfl
        intro R h
        obtain ⟨mr,no⟩ := mem_cut.mp h
        obtain ⟨sr,rx⟩ := good R (mem_cut.mp mr).1
        refine ⟨sr,?_⟩
        rcases sa.order sr with ar | ra | off
        · have strict := Proper.lt ⟨ar,no⟩ G
          have limit := size_bound G R
          have bad := best R mr
          omega
        · exact False.elim (no ra)
        · exact fun z rz => ⟨rx z rz,fun az => off z az rz⟩
      have add := split_length (fun R => Sub R A) sub
      omega
    · have zero : sub = [] := Classical.byContradiction fun ne =>
        has (List.exists_mem_of_ne_nil sub ne)
      have pos := size_pos G non
      rw [zero] at small
      simp only [List.length_nil] at small
      omega

theorem generated_count [Nonempty V] (nd : rs.Nodup)
    (good : ∀ R, R ∈ rs → Seen G k R) : rs.length + 1 ≤ 2 * G.vertices.length := by
  have non : ∃ x, AllV V x := ⟨Classical.choice (inferInstance : Nonempty V),trivial⟩
  have count := laminar_count G k non nd (fun R h => ⟨good R h,fun _ _ => trivial⟩)
  have bound := size_bound G (AllV V)
  omega

end CliqueCoverage
