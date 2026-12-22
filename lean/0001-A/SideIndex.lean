import Routing
import Refinement
import Chooser
namespace CliqueCoverage.Engine
open Desc
set_option autoImplicit false
variable {N : Nat} {G : Graph (Fin N)}
abbrev Row (N : Nat) := List (Fin N)
def asSet (xs : Row N) : PredV (Fin N) := fun x => x ∈ xs

structure View (G : Graph (Fin N)) where
  cut : Row N
  removed : Vector Bool N
  ids : IDs N
  mark : ∀ x : Fin N, removed[x.val] = true ↔ x ∈ cut
  path : ∀ x y : Fin N, x ∉ cut → y ∉ cut →
    (ids[x.val] = ids[y.val] ↔ side G (asSet cut) x y)

def induced (net : Network G) (mask : Vector Bool N) :=
  net.rows.filter fun e => !mask[e.1.val] && !mask[e.2.val]

theorem induced_mem (net : Network G) (xs : Row N) (m : Vector Bool N)
    (ok : ∀ x : Fin N, m[x.val] = true ↔ x ∈ xs) (x y : Fin N) :
    (x,y) ∈ induced net m ↔ G.edge x y ∧ x ∉ xs ∧ y ∉ xs := by
  simp only [induced,List.mem_filter,net.spec,Bool.and_eq_true]
  rw [← ok,← ok]
  simp

theorem side_ids (net : Network G) (xs : Row N) (m : Vector Bool N)
    (ok : ∀ x : Fin N, m[x.val] = true ↔ x ∈ xs) (x y : Fin N)
    (nx : x ∉ xs) (_ny : y ∉ xs) :
    same (batch (induced net m) (fresh N)) x y ↔ side G (asSet xs) x y := by
  let R := InZone G (initial _) (fun z => z ∉ xs)
  have eq : Equivalence (Walk R) :=
    ⟨fun _ => .start,fun p => Walk.back p,fun p h => Walk.append p h⟩
  have all : ∀ e ∈ induced net m, Walk R e.1 e.2 := by
    rintro ⟨u,v⟩ h
    obtain ⟨e,hu,hv⟩ := (induced_mem net xs m ok u v).mp h
    exact .step .start ⟨hu,hv,.inl e⟩
  constructor
  · intro same'
    exact ⟨nx,batch_sound eq (initial_sound eq) all x y same'⟩
  · intro side'
    have path : Walk R x y := side'.2
    clear side' _ny
    induction path with
    | start => rfl
    | @step u v _ edge ih =>
      rcases edge with ⟨u',v',e|uv|vu⟩
      · have inside := (induced_mem net xs m ok u v).mpr ⟨e,u',v'⟩
        exact Eq.trans ih ((batch_spec (fresh N) _).1 (u,v) inside)
      · exact (show u = v from uv) ▸ ih
      · exact (show u = v from Eq.symm vu) ▸ ih

@[noinline] def view (net : Network G) (xs : Row N) : View G :=
  let m := paint true xs (Vector.replicate N false)
  let ok : ∀ x : Fin N, m[x.val] = true ↔ x ∈ xs := by intro x; simp [m,painted]
  ⟨xs,m,Stamp.colors (induced net m),ok,fun x y nx ny =>
    (Stamp.color_iff _ x y).trans (side_ids net xs m ok x y nx ny)⟩

def View.live (v : View G) (x : Fin N) := !v.removed[x.val]
def View.color (v : View G) (x : Fin N) := v.ids[x.val]
theorem View.live_iff (v : View G) (x : Fin N) : v.live x = true ↔ x ∉ v.cut := by
  rw [← v.mark]; simp [View.live]

-- Distinct colors of the surviving members of A. A subset of the separator
-- is already inseparable for this cut and passes through unchanged.
def View.keys (v : View G) (A : Row N) :=
  ((A.filter v.live).map v.color).eraseDups

def View.part (v : View G) (A : Row N) (c : Fin N) :=
  A.filter fun x => v.removed[x.val] || decide (v.color x = c)

def View.split (v : View G) (A : Row N) :=
  let ks := v.keys A
  if ks.isEmpty then [A] else ks.map (v.part A)
end CliqueCoverage.Engine
