import SweepProof
import Bounds

namespace CliqueCoverage.Engine.Desc
set_option autoImplicit false
variable {V : Type} {q : Nat} {G : Graph V} {t : State V} {a : Adj q}
  {d : V → Nat} {r x y : V} {i : Nat}

theorem lower_level (f : BFS G t r d) (rx : t.R x) (le : i ≤ d x) :
    ∃ y, t.R y ∧ d y = i := by
  suffices ∀ n, ∀ z, t.R z → d z = i+n → ∃ y, t.R y ∧ d y = i from
    this (d x - i) x rx (by omega)
  intro n
  induction n with
  | zero => exact fun z hz h => ⟨z,hz,h⟩
  | succ n ih =>
    intro z hz eq
    obtain ⟨_,y,_,_,ry,_,e⟩ := f.pred _ hz (by omega)
    exact ih y ry (by omega)

theorem diameter (b : Layout G t a) (f : BFS G t r d) (x : V) (rx : t.R x) : d x < q := by
  let pay := fun j : Fin (d x + 1) => fun u : Fin q => ∃ z, t.R z ∧ b.id z = u ∧ d z = j.val
  have le : (List.finRange (d x+1)).length ≤ (List.finRange q).length := by
    apply packing (List.finRange q) pay (List.nodup_finRange _)
    · intro j _
      obtain ⟨z,rz,dz⟩ := lower_level (i := j.val) f rx (by omega)
      exact ⟨b.id z,List.mem_finRange _,z,rz,rfl,dz⟩
    · rintro j k u ne ⟨z,rz,ez,dz⟩ ⟨w,rw,ew,dw⟩
      exact ne (Fin.ext (dz.symm.trans ((f.constant z w rz rw
        ((b.same _ _ rz rw).mpr (ez.trans ew.symm))).trans dw)))
  simp only [List.length_finRange] at le
  omega

def heights (b : Layout G t a) (d : V → Nat) (f : ∃ r, BFS G t r d) (j : Fin q) : Fin q :=
  ⟨d (b.rep j),by obtain ⟨_,h⟩ := f; exact diameter b h _ (b.inside _)⟩

theorem at_id (b : Layout G t a) (f : ∃ r, BFS G t r d) (rx : t.R x) :
    (heights b d f (b.id x)).val = d x := by
  obtain ⟨r,bfs⟩ := f
  exact bfs.constant _ _ (b.inside _) rx ((b.same _ _ (b.inside _) rx).mpr (b.sectionID _))

theorem to_rep (b : Layout G t a) (f : ∃ r, BFS G t r d) (hx : high t d i x) :
    Walk (InZone G t (high t d i)) x (b.rep (b.id x)) := by
  have hz : high t d i (b.rep (b.id x)) :=
    ⟨b.inside _,Nat.le_trans hx.2 (Nat.le_of_eq (at_id b f hx.1).symm)⟩
  exact .step .start ⟨hx,hz,.inr (.inl ((b.same _ _ hx.1 hz.1).mpr (b.sectionID _).symm))⟩

theorem zone_iff (b : Layout G t a) (f : ∃ r, BFS G t r d) (j : Fin q) (x y : V) :
    zone G t d j.val x y ↔ high t d j.val x ∧ high t d j.val y ∧
      together (sweep (heights b d f) (arcs a)) j (b.id x) (b.id y) := by
  let Z := high t d j.val
  let R := fun u v => Walk (InZone G t Z) (b.rep u) (b.rep v)
  have eq : Equivalence R :=
    ⟨fun _ => .start,fun p => Walk.back p,fun p h => Walk.append p h⟩
  have ok : ∀ e ∈ arcs a, j.val ≤ (heights b d f e.1).val →
      j.val ≤ (heights b d f e.2).val → R e.1 e.2 := by
    rintro ⟨u,v⟩ m hu hv
    obtain ⟨z,w,rz,rw,rfl,rfl,edge⟩ := b.sound u v ((mem_arcs a _ _).mp m)
    have hz : Z z := ⟨rz,Nat.le_trans hu (Nat.le_of_eq (at_id b f rz))⟩
    have hw : Z w := ⟨rw,Nat.le_trans hv (Nat.le_of_eq (at_id b f rw))⟩
    exact ((to_rep b f hz).back.step ⟨hz,hw,.inl edge⟩).append (to_rep b f hw)
  obtain ⟨hit,sound⟩ := universal (heights b d f) (arcs a) j R eq ok
  constructor
  · intro h
    refine ⟨h.1,component_sub _ h,?_⟩
    have path := h.2
    clear h
    induction path with
    | start => rfl
    | @step z w _ e ih =>
      obtain ⟨hz,hw,jump⟩ := e
      have next : together (sweep (heights b d f) (arcs a)) j (b.id z) (b.id w) := by
        rcases jump with edge | zw | wz
        · by_cases same : b.id z = b.id w
          · rw [same]; rfl
          exact hit (b.id z,b.id w) ((mem_arcs _ _ _).mpr (b.visible _ _ hz.1 hw.1 edge same))
            (Nat.le_trans hz.2 (Nat.le_of_eq (at_id b f hz.1).symm))
            (Nat.le_trans hw.2 (Nat.le_of_eq (at_id b f hw.1).symm))
        · rw [(b.same _ _ hz.1 hw.1).mp zw]; rfl
        · rw [(b.same _ _ hw.1 hz.1).mp wz]; rfl
      exact Eq.trans ih next
  · rintro ⟨hx,hy,e⟩
    exact ⟨hx,((to_rep b f hx).append (sound _ _ e)).append (to_rep b f hy).back⟩

structure Zones (G : Graph V) (t : State V) (d : V → Nat) where
  lookup : ∀ i x, DecidablePred (zone G t d i x)

-- Materialize one index for the entire call. In particular neither a
-- new seed nor a new recursive child triggers another sweep here.
@[noinline] def build [DecidablePred t.R] (b : Layout G t a) (d : V → Nat)
    (f : ∃ r, BFS G t r d) : Zones G t d :=
  let index := sweep (heights b d f) (arcs a)
  ⟨fun i x y => if lt : i < q then
    let j : Fin q := ⟨i,lt⟩
    letI : DecidablePred (high t d i) := fun _ => by unfold high; infer_instance
    letI : Decidable (together index j (b.id x) (b.id y)) := by unfold together; infer_instance
    decidable_of_iff (high t d i x ∧ high t d i y ∧ together index j (b.id x) (b.id y))
      (zone_iff b f j x y).symm
    else isFalse (fun h => lt (Nat.lt_of_le_of_lt h.1.2
      (by obtain ⟨_,g⟩ := f; exact diameter b g _ h.1.1)))⟩
end CliqueCoverage.Engine.Desc
