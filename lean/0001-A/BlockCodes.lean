import ZoneIndex

namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N : Nat} {G : Graph (Fin N)} {t : State (Fin N)} {d : Fin N → Nat}

-- This is stronger than Valid, which only needs an equivalence inside R.
-- Reachable jobs never split an old class across the region boundary.
structure Codes (t : State (Fin N)) where
  ids : Vector Nat N
  spec : ∀ x y : Fin N, t.same x y ↔ ids[x.val] = ids[y.val]
  closed : ∀ x y, t.same x y → t.R x → t.R y

def Codes.first (N : Nat) : Codes (initial (Fin N)) where
  ids := Vector.ofFn Fin.val
  spec x y := by simp [initial,Fin.ext_iff]
  closed _ _ _ _ := trivial

@[instance_reducible] def Codes.rel (c : Codes t) : DecidableRel t.same :=
  fun x y => decidable_of_iff (c.ids[x.val] = c.ids[y.val]) (c.spec x y).symm

theorem Codes.lift (c : Codes t) (f : ∃ r, BFS G t r d)
    {x y : Fin N} (e : t.same x y) {i : Nat} (hx : high t d i x) : zone G t d i x y := by
  obtain ⟨r,b⟩ := f
  have ry := c.closed x y e hx.1
  have hy : high t d i y := ⟨ry,by rw [← b.constant x y hx.1 ry e]; exact hx.2⟩
  exact ⟨hx,.step .start ⟨hx,hy,.inr (.inl e)⟩⟩

-- Use disjoint ranges for the newly contracted high components and
-- unchanged low classes. A child stores N numbers instead of N² bits.
@[noinline] def Codes.next [DecidablePred t.R] (c : Codes t) (f : ∃ r, BFS G t r d)
    (z : Desc.Zones G t d) (k i : Nat) (a : Fin N) : Codes (child G k t d i a) := by
  letI : DecidablePred (high t d (i+1)) := fun _ => by unfold high; infer_instance
  let key := fun x : Fin N => if high t d (i+1) x then z.keyOf (i+1) x
    else z.width + c.ids[x.val]
  refine ⟨Vector.ofFn key,?_,?_⟩
  · intro x y
    simp only [Vector.getElem_ofFn,Fin.eta]
    change t.same x y ∨ zone G t d (i+1) x y ↔ key x = key y
    have forward (e : t.same x y) (h : high t d (i+1) x) :=
      (z.spec _ x y).mp (c.lift f e h)
    have rev (e : t.same x y) (h : high t d (i+1) y) :=
      (z.spec _ y x).mp (c.lift f ((c.spec y x).mpr ((c.spec x y).mp e).symm) h)
    rw [z.spec]
    unfold key
    have sx := z.small (i+1) x
    have sy := z.small (i+1) y
    have eq := c.spec x y
    split <;> split <;> grind
  · intro x y eq hx
    change zone G t d i a x at hx
    change zone G t d i a y
    have path : zone G t d i x y := by
      rcases (show merged G t d i x y from eq) with same | deep
      · exact c.lift f same (component_sub _ hx)
      · exact zone_span (Nat.le_succ i) (show zone G t d (i+1) x x from ⟨deep.1,.start⟩) deep
    exact ⟨hx.1,hx.2.append path.2⟩
end CliqueCoverage.Engine
