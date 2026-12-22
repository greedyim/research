import Regroup

set_option autoImplicit false
namespace CliqueCoverage
namespace DAG
open Classical
variable {V : Type} {G : Graph V} {k n i : Nat} {t : State V}
  {A B C R P : PredV V} {x y a r : V} {d : V → Nat}
variable [Nonempty V] {start : V} {edges : List (V × V)}

-- The buffer used by the record test receives one stored tag per block.
theorem one_event_list (conn : Connected G.edge (AllV V))
    (l : Layer G k start n edges) {p : History V} {o : V} (h : Route G k start n p t o) :
    recordEvents l p t =
      (cutList (fun b => b.path = p ∧ b.state = t) l.blocks).flatMap
        (fun b => events G (tag G t b.rep)) := by
  let xs := cutList (fun b => b.path = p ∧ b.state = t) l.blocks
  have val := generated_valid conn h.generated
  have each : ∀ b, b ∈ xs →
      inheritTag G k (tag G t) (cell t b.rep) = tag G t b.rep := by
    intro b m
    obtain ⟨mb,_,eq⟩ := mem_cut.mp m
    exact inherit_cell h.generated val (eq ▸ (l.good _ mb).2)
  unfold recordEvents parts
  rw [List.flatMap_map]
  generalize eq : cutList (fun b => b.path = p ∧ b.state = t) l.blocks = ys
  change ∀ b, b ∈ cutList (fun b => b.path = p ∧ b.state = t) l.blocks → _ at each
  rw [eq] at each
  clear eq
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    simp only [List.flatMap_cons,each a List.mem_cons_self,
      ih (fun b m => each b (List.mem_cons_of_mem _ m))]

theorem record_tag (conn : Connected G.edge (AllV V))
    (l : Layer G k start n edges) {p : History V} {o : V} (h : Route G k start n p t o) :
    readTag (process k (recordEvents l p t)) =
      cap G k (labelUnion G t) (¬ Clean t) := by
  rw [recordEvents,regroup G,(partition conn l h).2,inheritTag]
  have eq : poisoned (tag G t) t.R ↔ ¬ Clean t := by
    rw [poisoned_iff]
    exact ⟨fun ⟨x,tx,bad⟩ good => good x tx bad,
      fun no => Classical.byContradiction (fun f => no (fun x tx bad => f ⟨x,tx,bad⟩))⟩
  by_cases good : Clean t
  · have same : contents (tag G t) t.R = labelUnion G t := by
      funext z
      apply propext
      constructor
      · rintro ⟨x,tx,S,e,sz⟩
        rw [tag,ite_eq_right (good x tx)] at e
        cases e
        exact ⟨x,tx,sz⟩
      · rintro ⟨x,tx,sz⟩
        exact ⟨x,tx,_,ite_eq_right (good x tx),sz⟩
    rw [same,propext eq]
  · unfold cap
    rw [ite_eq_left (Or.inr (eq.mpr good)),ite_eq_left (Or.inr good)]

omit [Nonempty V] in
theorem buffer_test [DecidableEq V] (G : Graph V) (k : Nat) (es : List (Option V)) :
    nonemptyResult (process k es) = true ↔
      ∃ S, readTag (process k es) = some S ∧ 1 ≤ size G S := by
  have h := process_correct G k es
  cases e : process k es with
  | none => simp [nonemptyResult,readTag]
  | some b =>
    rw [e] at h
    change Represents k es b at h
    have len : size G (fun x => x ∈ b.ids) = b.count :=
      (size_from_ids h.2.1 (fun _ => Iff.rfl) G).trans h.2.2.1.symm
    simp only [nonemptyResult,decide_eq_true_eq,readTag,Option.some.injEq]
    constructor
    · exact fun pos => ⟨_,rfl,len.symm ▸ pos⟩
    · rintro ⟨_,rfl,pos⟩
      exact len ▸ pos

theorem accept_iff (conn : Connected G.edge (AllV V)) (l : Layer G k start n edges)
    (b : BlockOcc V) (m : b ∈ calls l) : accept l b = true ↔ Passes G k b := by
  have h := (l.good b (mem_cut.mp m).1).1
  rw [accept,buffer_test G,record_tag conn l h,cap,Passes]
  split
  · rename_i no
    constructor
    · rintro ⟨_,e,_⟩; contradiction
    · exact fun ok => False.elim (no.elim (Nat.not_lt_of_ge ok.2.2) (fun f => f ok.1))
  · rename_i good
    constructor
    · rintro ⟨_,e,pos⟩
      cases e
      exact ⟨Classical.byContradiction fun no => good (.inr no),pos,
        Nat.le_of_not_gt fun big => good (.inl big)⟩
    · exact fun ok => ⟨_,rfl,ok.2.1⟩

theorem buffer_log (conn : Connected G.edge (AllV V)) (L : Levels G k start edges) :
    bufferedRows L = logRows L := by
  have per : ∀ i, ((calls (L i)).filter (accept (L i))).map (fun b => b.state.R) =
      rowsAt (L i) := by
    intro i
    unfold rowsAt cutList
    have eq := accept_iff conn (L i)
    congr 1
    generalize calls (L i) = xs at eq ⊢
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      have rest := ih (fun a m => eq a (List.mem_cons_of_mem _ m))
      simp only [List.filter_cons,decide_eq_true_eq,eq b List.mem_cons_self,rest]
  unfold bufferedRows logRows
  simp only [per]

end DAG
end CliqueCoverage
