import BlockCodes
import Reach
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N : Nat} {G : Graph (Fin N)} {t : State (Fin N)}

-- One expensive predicate evaluation on the first active member of
-- each class. Read the completed table once into a vertex mask.
abbrev Flags := Std.HashMap Nat Bool

variable (c : Codes t) (P : PredV (Fin N)) [DecidablePred P]

def fill : List (Fin N) → Flags → Flags
  | [], m => m
  | x::xs, m =>
    let i := c.ids[x.val]
    if m[i]?.isSome then fill xs m
    else fill xs (m.insert i (decide (P x)))

theorem existing (xs : List (Fin N)) (m : Flags) (i : Nat) (b : Bool)
    (h : m[i]? = some b) : (fill c P xs m)[i]? = some b := by
  induction xs generalizing m with
  | nil => exact h
  | cons x xs ih =>
    rw [fill]
    dsimp only
    split
    · exact ih _ h
    · rename_i miss
      apply ih
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i e
        rw [eq_of_beq e,h] at miss
        contradiction
      · exact h

theorem filled (constant : ∀ x y, t.same x y → (P x ↔ P y))
    (xs : List (Fin N)) (x : Fin N) (hit : x ∈ xs) (m : Flags)
    (miss : m[c.ids[x.val]]? = none) :
    (fill c P xs m)[c.ids[x.val]]? = some (decide (P x)) := by
  induction xs generalizing m with
  | nil => contradiction
  | cons y ys ih =>
    rw [fill]
    dsimp only
    by_cases same : c.ids[y.val] = c.ids[x.val]
    · rw [same,miss]
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
      apply existing
      rw [Std.HashMap.getElem?_insert]
      simp [constant y x ((c.spec y x).mpr same)]
    · have mem : x ∈ ys := (List.mem_cons.mp hit).resolve_left (fun e => same (by subst y; rfl))
      split
      · exact ih mem _ miss
      · apply ih mem; simp [Std.HashMap.getElem?_insert,same,miss]

@[noinline] def byClass [DecidablePred t.R]
    (constant : ∀ x y, t.same x y → (P x ↔ P y))
    (inside : ∀ x, P x → t.R x) : Cached (DecidablePred P) :=
  let active := (List.finRange N).filter fun x => decide (t.R x)
  let m := fill c P active ∅
  let mask := Vector.ofFn fun x : Fin N =>
    if t.R x then m[c.ids[x.val]]?.getD false else false
  ⟨fun x => decidable_of_iff (mask[x.val] = true) (by
    by_cases h : t.R x
    · have hit : x ∈ active := by simp [active,h]
      have eq := filled c P constant active x hit ∅ (by simp)
      simp [mask,m,h,eq]
    · simp [mask,h,show ¬ P x from fun p => h (inside x p)])⟩

variable {k i : Nat} {d : Fin N → Nat} {a : Fin N}

theorem flag_constant (z : Codes (child G k t d i a)) (x y : Fin N)
    (h : (child G k t d i a).same x y) :
    (child G k t d i a).bad x ↔ (child G k t d i a).bad y := by
  let b := skeleton G t d i a
  have same (u : Fin N) : b.same x u ↔ b.same y u := by
    change (child G k t d i a).same x u ↔ (child G k t d i a).same y u
    rw [z.spec,z.spec,(z.spec x y).mp h]
  have eq : label G b x = label G b y := by
    funext w
    simp only [label,same]
  unfold child
  dsimp only
  unfold b at eq same
  simp only [eq,same]

theorem flag_inside (z : Codes (child G k t d i a)) (x : Fin N)
    (h : (child G k t d i a).bad x) : (child G k t d i a).R x := by
  classical
  have back (u : Fin N) (hu : (child G k t d i a).R u)
      (e : (child G k t d i a).same x u) :=
    z.closed u x ((z.spec u x).mpr ((z.spec x u).mp e).symm) hu
  rcases h with big | ⟨u,hu,e,_⟩
  · have pos := Nat.lt_of_le_of_lt (Nat.zero_le k) big
    unfold size tally at pos
    obtain ⟨w,_,hit⟩ := List.countP_pos_iff.mp pos
    obtain ⟨_,u,hu,e,_⟩ := of_decide_eq_true hit
    exact back u hu e
  · exact back u hu e
end CliqueCoverage.Engine
