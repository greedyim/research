/-
  Family 0001-A: coverage of a bounded clique minimal separator.
  Lean 4.37.0, standard library only. This is a mathematical search
  specification on original vertices, not a verification of C++.
-/
import Std

set_option autoImplicit false
namespace CliqueCoverage
open Classical

abbrev PredV (V : Type) := V → Prop

variable {V : Type}

def Sub (X Y : PredV V) := ∀ x, X x → Y x
def Meets (X Y : PredV V) := ∃ x, X x ∧ Y x
def Apart (X Y : PredV V) := ∀ x, X x → Y x → False

structure Graph (V : Type) where
  vertices : List V
  nodup : vertices.Nodup
  covers : ∀ v, v ∈ vertices
  edge : V → V → Prop
  symm : ∀ {x y}, edge x y → edge y x
  simple : ∀ x, ¬ edge x x

variable {G : Graph V} {S X Y : PredV V} {k : Nat}

noncomputable def tally (vs : List V) (X : PredV V) : Nat :=
  vs.countP (fun x => decide (X x))

noncomputable def size (G : Graph V) (X : PredV V) := tally G.vertices X

theorem tally_mono (h : Sub X Y) (vs : List V) : tally vs X ≤ tally vs Y := by
  induction vs with
  | nil => simp [tally]
  | cons x xs ih =>
    unfold tally at *
    rw [List.countP_cons, List.countP_cons]
    by_cases hx : X x
    · simp [hx, h x hx, ih]
    · simp only [decide_eq_true_eq, ite_eq_right hx]
      omega

theorem tally_strict (h : Sub X Y) {a : V} (ha : Y a) (hn : ¬ X a)
    (vs : List V) (mem : a ∈ vs) : tally vs X < tally vs Y := by
  induction vs with
  | nil => simp at mem
  | cons x xs ih =>
    have le := tally_mono h xs
    rcases List.mem_cons.mp mem with eq | rest
    · subst x
      unfold tally at *
      rw [List.countP_cons, List.countP_cons]
      simp [ha, hn]
      omega
    · specialize ih rest
      unfold tally at *
      rw [List.countP_cons, List.countP_cons]
      by_cases hx : X x
      · simp [hx, h x hx, ih]
      · simp only [decide_eq_true_eq, ite_eq_right hx]
        omega

theorem strictly {a : V} (h : Sub X Y) (ha : Y a) (hn : ¬ X a) :
    size G X < size G Y := tally_strict h ha hn _ (G.covers a)

-- Induction principle for connectivity: any nonempty relatively closed
-- subset of X is all of X.
def Connected (E : V → V → Prop) (X : PredV V) :=
  ∀ P : PredV V, Meets X P →
    (∀ x y, X x → P x → X y → E x y → P y) → Sub X P

def Boundary (G : Graph V) (X : PredV V) : PredV V :=
  fun v => ¬ X v ∧ ∃ x, X x ∧ G.edge x v

structure Full (G : Graph V) (S X : PredV V) : Prop where
  nonempty : ∃ x, X x
  connected : Connected G.edge X
  boundary : ∀ v, Boundary G X v ↔ S v

theorem Full.away (h : Full G S X) {x : V} (hx : X x) : ¬ S x :=
  fun hs => ((h.boundary x).mpr hs).1 hx

theorem Full.exit (h : Full G S X) {x y : V} (hx : X x)
    (e : G.edge x y) (hy : ¬ X y) : S y :=
  (h.boundary y).mp ⟨hy, x, hx, e⟩

def Clique (G : Graph V) (S : PredV V) :=
  ∀ x y, S x → S y → x ≠ y → G.edge x y

-- A quotient is represented on the original vertices. A block is selected
-- by any of its representatives. Only values inside R matter.
structure State (V : Type) where
  R : PredV V
  same : V → V → Prop
  refl : ∀ x, same x x
  real : PredV V
  bad : PredV V

variable {t : State V} {r : V}

def initial (V : Type) : State V where
  R := fun _ => True
  same := Eq
  refl := fun _ => rfl
  real := fun _ => True
  bad := fun _ => False

def jump (G : Graph V) (t : State V) (x y : V) :=
  G.edge x y ∨ t.same x y ∨ t.same y x

def label (G : Graph V) (t : State V) (x : V) : PredV V :=
  fun v => ¬ t.R v ∧ ∃ u, t.R u ∧ t.same x u ∧ G.edge u v

def inside (S : PredV V) (t : State V) : PredV V := fun x => S x ∧ t.R x
def outside (S : PredV V) (t : State V) : PredV V := fun x => S x ∧ ¬ t.R x

structure Intact (t : State V) (X : PredV V) : Prop where
  kept : Sub X t.R
  whole : ∀ x y, X x → t.R y → (t.same x y ∨ t.same y x) → X y
  clean : ∀ x, X x → ¬ t.bad x

-- Reflexive transitive closure, with step conditions encoded in E.
inductive Walk (E : V → V → Prop) (a : V) : V → Prop
  | start : Walk E a a
  | step {x y} : Walk E a x → E x y → Walk E a y

-- 'first' describes the prefix up to the first vertex labelled P.
-- A shortest path is unnecessary. Equality is expressed by inclusion
-- in both directions, independent of the enumeration of a label.
def Matches (P Q : PredV V) := Sub P Q ∧ Sub Q P

def First (G : Graph V) (t : State V) (r : V) :=
  ∃ w, t.R w ∧ ¬ Sub (label G t w) (label G t r) ∧
    Walk (fun x y => t.R x ∧ t.R y ∧ jump G t x y ∧
      ¬ Matches (label G t x) (label G t r)) w r

def Maximal (G : Graph V) (t : State V) (r : V) :=
  ∀ v, t.R v → size G (label G t v) ≤ size G (label G t r)

-- The initial call may use any root. For the maximal-label branches we
-- allow arbitrary ties and even relax the priority of the shortcut.
def Pick (G : Graph V) (k : Nat) (t : State V) (r : V) :=
  t.R r ∧ (t = initial V ∨ t.bad r ∨
    (Maximal G t r ∧ (size G (label G t r) = k ∨ First G t r ∨
      ∀ v, t.R v → Sub (label G t v) (label G t r))))

theorem label_le (h : Full G S X) (u : Intact t X) (xr : X r) :
    Sub (label G t r) (outside S t) := by
  rintro v ⟨nv, x, rx, same, e⟩
  exact ⟨h.exit (u.whole r x xr rx (.inl same)) e (fun xv => nv (u.kept v xv)), nv⟩

theorem outside_le (c : Clique G S) {f : V} (hf : inside S t f) :
    Sub (outside S t) (label G t f) := by
  rintro v ⟨sv, nv⟩
  exact ⟨nv, f, hf.2, t.refl f, c f v hf.1 sv (fun e => nv (e ▸ hf.2))⟩

theorem max_eq (h : Full G S X) (u : Intact t X) (c : Clique G S)
    (xr : X r) (m : Maximal G t r) {f : V} (hf : inside S t f) :
    Matches (label G t f) (label G t r) := by
  have le : Sub (label G t r) (label G t f) :=
    fun v hv => outside_le c hf v (label_le h u xr v hv)
  refine ⟨?_, le⟩
  intro v hv
  apply Classical.byContradiction
  intro hn
  exact (Nat.not_lt_of_ge (m f hf.2)) (strictly le hv hn)

theorem no_first (h : Full G S X) (u : Intact t X) (c : Clique G S)
    (xr : X r) (m : Maximal G t r) (non : Meets S t.R) (w : First G t r) : False := by
  obtain ⟨a, ra, diff, path⟩ := w
  have out : ¬ X a := by
    intro xa
    obtain ⟨f, sf, rf⟩ := non
    have hf : inside S t f := ⟨sf, rf⟩
    exact diff (fun v hv => (max_eq h u c xr m hf).1 v
      (outside_le c hf v (label_le h u xa v hv)))
  have avoid : ∀ z, Walk (fun x y => t.R x ∧ t.R y ∧ jump G t x y ∧
      ¬ Matches (label G t x) (label G t r)) a z → ¬ X z := by
    intro z p
    induction p with
    | start => exact out
    | @step x y _ edge ih =>
      intro xy
      rcases edge with ⟨rx, _, jumpxy, notP⟩
      rcases jumpxy with e | b
      · exact notP (max_eq h u c xr m ⟨h.exit xy (G.symm e) ih, rx⟩)
      · exact ih (u.whole y x xy rx b.symm)
  exact avoid r path xr

-- Paper A, Lemma 3.1. Even at the initial call the boundary equality holds.
theorem root_boundary (h : Full G S X) (u : Intact t X) (c : Clique G S)
    (sk : size G S ≤ k) (non : Meets S t.R) (p : Pick G k t r) (xr : X r) :
    (t = initial V ∨ ∀ v, t.R v → Sub (label G t v) (label G t r)) ∧
    ∀ v, Boundary G t.R v ↔ outside S t v := by
  obtain ⟨f, sf, rf⟩ := non
  have hf : inside S t f := ⟨sf, rf⟩
  have all : ∀ v, t.R v → Sub (label G t v) (label G t r) := by
    rcases p.2 with init | bad | ⟨m, how⟩
    · subst t
      exact fun _ _ _ a => False.elim (a.1 trivial)
    · exact False.elim (u.clean r xr bad)
    · rcases how with cap | first | last
      · have incl : Sub (label G t r) S := fun v hv => (label_le h u xr v hv).1
        have lt : size G (label G t r) < size G S :=
          strictly incl sf (fun hv => hv.1 rf)
        omega
      · exact False.elim (no_first h u c xr m ⟨f,sf,rf⟩ first)
      · exact last
  refine ⟨.inr all, ?_⟩
  intro v
  constructor
  · rintro ⟨nv, x, rx, e⟩
    exact label_le h u xr v (all x rx v ⟨nv, x, rx, t.refl x, e⟩)
  · intro sv
    obtain ⟨nv, x, rx, _, e⟩ := outside_le c hf v sv
    exact ⟨nv, x, rx, e⟩

-- If a loss occurs, every full component must currently be wholly inside.
theorem loss_forces_inside (h : Full G S X) (u : Intact t X) (c : Clique G S)
    (sk : size G S ≤ k) (non : Meets S t.R) (p : Pick G k t r) (xr : X r)
    (other : Full G S Y) : Sub Y t.R := by
  have boundary := (root_boundary h u c sk non p xr).2
  have enter : ∀ x y, t.R x → Y y → G.edge x y → t.R y := by
    intro x y rx yy e
    apply Classical.byContradiction
    intro ny
    exact other.away yy ((boundary y).mp ⟨ny, x, rx, e⟩).1
  obtain ⟨f, sf, rf⟩ := non
  obtain ⟨y, yy, e⟩ := ((other.boundary f).mpr sf).2
  exact other.connected t.R ⟨y, yy, enter f y rf yy (G.symm e)⟩
    (fun a b _ ra yb ab => enter a b ra yb ab)

-- Distances are certified locally. A positive level has a descending
-- edge from some representative of the block.
structure BFS (G : Graph V) (t : State V) (r : V) (d : V → Nat) : Prop where
  zero : ∀ v, t.R v → (d v = 0 ↔ t.same v r)
  lip : ∀ x y, t.R x → t.R y → G.edge x y → d y ≤ d x + 1
  pred : ∀ x, t.R x → d x ≠ 0 →
    ∃ z y, t.R z ∧ t.same x z ∧ t.R y ∧ G.edge z y ∧ d y + 1 = d x
  constant : ∀ x y, t.R x → t.R y → t.same x y → d x = d y

theorem minimum (Z : PredV V) (d : V → Nat) (non : ∃ v, Z v) :
    ∃ v, Z v ∧ ∀ w, Z w → d v ≤ d w := by
  have aux : ∀ n, ∀ v, Z v → d v = n → ∃ z, Z z ∧ ∀ w, Z w → d z ≤ d w := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hv eq
      by_cases good : ∀ w, Z w → d v ≤ d w
      · exact ⟨v, hv, good⟩
      · obtain ⟨w, hw⟩ := Classical.not_forall.mp good
        have zw : Z w := Classical.byContradiction (fun hn => hw (fun h => False.elim (hn h)))
        exact ih (d w) (by rw [← eq]; exact Nat.lt_of_not_ge (fun le => hw (fun _ => le))) w zw rfl
  obtain ⟨v, hv⟩ := non
  exact aux (d v) v hv rfl

variable {d : V → Nat} {f : V}

-- Paper A, Lemma 4.1, metric part. Both the lower bound and attainment.
theorem layer_distance (h : Full G S X) (u : Intact t X)
    (root : t.R r) (b : BFS G t r d) (safe : ¬ X r)
    (hf : inside S t f) (minF : ∀ v, inside S t v → d f ≤ d v) :
    (∀ x, X x → d f + 1 ≤ d x) ∧ ∃ x, X x ∧ d x = d f + 1 := by
  obtain ⟨x, hx, mx⟩ := minimum X d h.nonempty
  have pos : d x ≠ 0 := fun eq =>
    safe (u.whole x r hx root (.inl ((b.zero x (u.kept x hx)).mp eq)))
  obtain ⟨z, y, rz, xz, ry, e, eq⟩ := b.pred x (u.kept x hx) pos
  have ny : ¬ X y := fun hy => (Nat.not_lt_of_ge (mx y hy)) (by omega)
  have sy := h.exit (u.whole x z hx rz (.inl xz)) e ny
  have fl := minF y ⟨sy, ry⟩
  have lower : ∀ v, X v → d f + 1 ≤ d v := by
    intro v hv
    have := mx v hv
    omega
  obtain ⟨a, xa, ea⟩ := ((h.boundary f).mpr hf.1).2
  exact ⟨lower, a, xa, Nat.le_antisymm
    (b.lip f a hf.2 (u.kept a xa) (G.symm ea)) (lower a xa)⟩

-- Components of an induced quotient are lifted back to original vertices.
-- An edge of a walk may also move within a contracted block.
def InZone (G : Graph V) (t : State V) (Z : PredV V) (x y : V) :=
  Z x ∧ Z y ∧ jump G t x y

def component (G : Graph V) (t : State V) (Z : PredV V) (a : V) : PredV V :=
  fun y => Z a ∧ Walk (InZone G t Z) a y

theorem component_sub {Z : PredV V} {a : V} :
    Sub (component G t Z a) Z := by
  rintro y ⟨za, path⟩
  cases path with
  | start => exact za
  | step _ e => exact e.2.1

theorem component_extend {Z : PredV V} {a x y : V}
    (cx : component G t Z a x) (zy : Z y) (e : G.edge x y) :
    component G t Z a y :=
  ⟨cx.1, .step cx.2 ⟨component_sub x cx, zy, .inl e⟩⟩

theorem connected_in {Z : PredV V} {a : V} (h : Full G S X)
    (sub : Sub X Z) (meet : Meets X (component G t Z a)) :
    Sub X (component G t Z a) :=
  h.connected _ meet (fun _ y _ cx xy e => component_extend cx (sub y xy) e)

-- If Z avoids S, every such walk starting in X stays there. We prove
-- membership equivalence so either orientation of a contracted block works.
theorem no_cross (h : Full G S X) (u : Intact t X)
    {Z : PredV V} (sub : Sub Z t.R) (sep : Apart Z S) {x y : V}
    (path : component G t Z x y) : X x ↔ X y := by
  have step : ∀ a b, Z a → Z b → jump G t a b → X a → X b := by
    intro a b _ zb j xa
    rcases j with e | block
    · exact Classical.byContradiction (fun nb => sep b zb (h.exit xa e nb))
    · exact u.whole a b xa (sub b zb) block
  obtain ⟨_, p⟩ := path
  induction p with
  | start => exact Iff.rfl
  | @step a b _ e ih =>
    obtain ⟨za, zb, j⟩ := e
    have back : jump G t b a := j.imp G.symm Or.symm
    exact ih.trans ⟨step a b za zb j, step b a zb za back⟩

def high (t : State V) (d : V → Nat) (i : Nat) : PredV V :=
  fun v => t.R v ∧ i ≤ d v

def zone (G : Graph V) (t : State V) (d : V → Nat) (i : Nat) (a : V) :=
  component G t (high t d i) a

-- At level i precisely the components strictly above i are contracted.
def merged (G : Graph V) (t : State V) (d : V → Nat) (i : Nat) (x y : V) :=
  t.same x y ∨ zone G t d (i+1) x y

def virtualTouch (G : Graph V) (t : State V) (C : PredV V) (u : V) :=
  ∃ y, t.R y ∧ ¬ C y ∧ ¬ t.real y ∧ G.edge u y

def skeleton (G : Graph V) (t : State V) (d : V → Nat) (i : Nat) (a : V) :
    State V where
  R := zone G t d i a
  same := merged G t d i
  refl := fun x => .inl (t.refl x)
  real := fun x => t.real x ∧ d x = i
  bad := fun _ => False

-- Exact mathematical labels with a separate forbidden bit. No storage or
-- imperative update rule is assumed here.
def child (G : Graph V) (k : Nat) (t : State V) (d : V → Nat) (i : Nat) (a : V) :
    State V :=
  let c := skeleton G t d i a
  { c with bad := fun x =>
      k < size G (label G c x) ∨
      ∃ u, c.R u ∧ c.same x u ∧ (t.bad u ∨ virtualTouch G t c.R u) }

variable {i : Nat} {a : V}

theorem child_sub : Sub (child G k t d i a).R (high t d i) :=
  component_sub (G := G) (t := t) (a := a)

def RealFront (S : PredV V) (t : State V) :=
  ∀ v, inside S t v → t.real v

theorem next_front (real : RealFront S t) (c : Clique G S)
    (b : BFS G t r d) (hf : inside S t f) :
    RealFront S (child G k t d (d f+1) a) := by
  intro v hv
  obtain ⟨rv, lo⟩ := child_sub v hv.2
  have ne : f ≠ v := by intro e; subst v; omega
  exact ⟨real v ⟨hv.1, rv⟩, Nat.le_antisymm (b.lip f v hf.2 rv (c f v hf.1 hv.1 ne)) lo⟩

theorem next_smaller (hf : inside S t f) :
    size G (inside S (child G k t d (d f+1) a)) < size G (inside S t) := by
  apply strictly (a := f) _ hf
  · intro h
    have := (child_sub f h.2).2
    omega
  · exact fun v hv => ⟨hv.1, (child_sub v hv.2).1⟩

theorem deep_avoids (c : Clique G S) (b : BFS G t r d)
    (hf : inside S t f) : Apart (high t d (d f+1+1)) S := by
  rintro v ⟨rv, hi⟩ sv
  have ne : f ≠ v := by intro e; subst v; omega
  have := b.lip f v hf.2 rv (c f v hf.1 sv ne)
  omega

theorem preserve (h : Full G S X) (u : Intact t X) (real : RealFront S t)
    (sk : size G S ≤ k) (deep : Apart (high t d (i+1)) S)
    (kept : Sub X (zone G t d i a)) : Intact (child G k t d i a) X := by
  have whole : ∀ x y, X x → zone G t d i a y →
      (merged G t d i x y ∨ merged G t d i y x) → X y := by
    intro x y xx cy rel
    have ry : t.R y := (component_sub y cy).1
    have sub : Sub (high t d (i+1)) t.R := fun _ h' => h'.1
    rcases rel with (xy | xy) | (yx | yx)
    · exact u.whole x y xx ry (.inl xy)
    · exact (no_cross h u sub deep xy).mp xx
    · exact u.whole x y xx ry (.inr yx)
    · exact (no_cross h u sub deep yx).mpr xx
  refine ⟨kept, whole, ?_⟩
  intro x xx bad
  rcases bad with large | ⟨z, cz, xz, fail⟩
  · have incl : Sub (label G (skeleton G t d i a) x) S := by
      rintro y ⟨ny, z, cz, xz, e⟩
      exact h.exit (whole x z xx cz (.inl xz)) e (fun xy => ny (kept y xy))
    exact (Nat.not_lt_of_ge (Nat.le_trans (tally_mono incl G.vertices) sk)) large
  · have xz' := whole x z xx cz (.inl xz)
    rcases fail with old | ⟨y, ry, ny, virt, e⟩
    · exact u.clean z xz' old
    · exact virt (real y ⟨h.exit xz' e (fun xy => ny (kept y xy)), ry⟩)

-- Search contract. A run need only contain the specified states. It may
-- visit others. All positive cuts use the SAME root and distance function.
def CanSplit (t : State V) :=
  ∃ x y, t.R x ∧ t.R y ∧ ¬ t.same x y

structure Run (G : Graph V) (k : Nat) (seen : Nat → State V → Prop) : Prop where
  start : seen 0 (initial V)
  expand : ∀ depth t, seen depth t → depth < k → CanSplit t →
    ∃ r d, Pick G k t r ∧ BFS G t r d ∧
      ∀ i a, 0 < i → high t d i a → seen (depth+1) (child G k t d i a)

-- The mathematical record test is made on entry, before either return.
def Recorded (G : Graph V) (k : Nat) (seen : Nat → State V → Prop)
    (S X : PredV V) :=
  ∃ depth t, seen depth t ∧ depth ≤ size G S ∧ t.R = X ∧
    (∀ x, t.R x → ¬ t.bad x) ∧ (∀ y, Boundary G t.R y ↔ S y) ∧
    (∃ s, S s) ∧ size G S ≤ k

variable {seen : Nat → State V → Prop} {depth : Nat}

theorem split_possible (h : Full G S X) (u : Intact t X) (m : Meets S t.R) :
    CanSplit t := by
  obtain ⟨f, sf, rf⟩ := m
  obtain ⟨x, xx⟩ := h.nonempty
  exact ⟨x, f, u.kept x xx, rf, fun eq => h.away (u.whole x f xx rf (.inl eq)) sf⟩

-- The second component may have lost a vertex. In that case the first
-- one is protected against every possible later root.
def Tracked (t : State V) (Y : PredV V) := Intact t Y ∨ ¬ Sub Y t.R

theorem choose_survivor (h : Full G S X) (j : Full G S Y) (sep : Apart X Y)
    (u : Intact t X) (v : Tracked t Y) (c : Clique G S) (sk : size G S ≤ k)
    (non : Meets S t.R) (p : Pick G k t r) :
    (Intact t X ∧ ¬ X r ∧ Tracked t Y) ∨ (Intact t Y ∧ ¬ Y r ∧ Tracked t X) := by
  by_cases hit : X r
  · have all := loss_forces_inside h u c sk non p hit j
    exact .inr ⟨v.resolve_right (fun missing => missing all), sep r hit, .inl u⟩
  · exact .inl ⟨u, hit, v⟩

-- When the internal frontier becomes empty the chosen child is exactly X.
theorem isolated (h : Full G S X) (u : Intact t X) (xa : X a)
    (kept : Sub X (zone G t d i a)) (empty : ¬ Meets S (zone G t d i a)) :
    zone G t d i a = X := by
  apply funext
  intro y
  refine propext ⟨?_, kept y⟩
  rintro ⟨ha, path⟩
  induction path with
  | start => exact xa
  | @step x y path e ih =>
    obtain ⟨_, hy, step⟩ := e
    rcases step with edge | same
    · apply Classical.byContradiction
      intro ny
      exact empty ⟨y, h.exit ih edge ny, ha, .step path ⟨component_sub x ⟨ha, path⟩, hy, .inl edge⟩⟩
    · exact u.whole x y ih hy.1 same

theorem advance (h : Full G S X) (j : Full G S Y)
    (u : Intact t X) (safe : ¬ X r) (v : Tracked t Y)
    (c : Clique G S) (sk : size G S ≤ k) (real : RealFront S t)
    (p : Pick G k t r) (b : BFS G t r d)
    (hf : inside S t f) (minF : ∀ z, inside S t z → d f ≤ d z)
    (children : ∀ i a, 0 < i → high t d i a → seen (depth+1) (child G k t d i a)) :
    ∃ t', seen (depth+1) t' ∧ size G (inside S t') < size G (inside S t) ∧
      RealFront S t' ∧ Intact t' X ∧ Tracked t' Y ∧ (Meets S t'.R ∨ t'.R = X) := by
  obtain ⟨lower, a, xa, _⟩ := layer_distance h u p.1 b safe hf minF
  let i := d f + 1
  let t' := child G k t d i a
  have sub : Sub X (high t d i) := fun x xx => ⟨u.kept x xx, lower x xx⟩
  have next := children i a (Nat.zero_lt_succ _) (sub a xa)
  have kept : Sub X (zone G t d i a) :=
    connected_in h sub ⟨a, xa, sub a xa, .start⟩
  have deep := deep_avoids c b hf
  refine ⟨t', next, next_smaller hf, next_front real c b hf,
    preserve h u real sk deep kept, ?_, ?_⟩
  · by_cases all : Sub Y t'.R
    · have prior : Sub Y t.R := fun y yy => (child_sub y (all y yy)).1
      have old := v.resolve_right (fun missing => missing prior)
      exact .inl (preserve j old real sk deep all)
    · exact .inr all
  · by_cases m : Meets S t'.R
    · exact .inl m
    · exact .inr (isolated h u xa kept m)

theorem record_now (h : Full G S X) (u : Intact t X)
    (visit : seen depth t) (bound : depth ≤ size G S) (eq : t.R = X)
    (non : ∃ x, S x) (sk : size G S ≤ k) : Recorded G k seen S X := by
  refine ⟨depth,t,visit,bound,eq,?_,?_,non,sk⟩
  · rw [eq]; exact u.clean
  · rw [eq]; exact h.boundary

theorem track_pair (run : Run G k seen) (c : Clique G S)
    (non : ∃ x, S x) (sk : size G S ≤ k)
    (budget : Nat) (h : Full G S X) (j : Full G S Y) (sep : Apart X Y)
    (visit : seen depth t) (bound : depth + size G (inside S t) ≤ size G S)
    (left : size G (inside S t) ≤ budget)
    (real : RealFront S t) (u : Intact t X) (v : Tracked t Y)
    (front : Meets S t.R ∨ t.R = X) :
    Recorded G k seen S X ∨ Recorded G k seen S Y := by
  induction budget generalizing X Y depth t with
  | zero =>
    rcases front with ⟨f, sf, rf⟩ | eq
    · have lt : size G (fun _ => False) < size G (inside S t) :=
        strictly (a := f) (fun _ a => False.elim a) ⟨sf,rf⟩ (fun a => a)
      omega
    · exact .inl (record_now h u visit (by omega) eq non sk)
  | succ budget ih =>
    rcases front with m | eq
    · obtain ⟨f0,s0,r0⟩ := m
      have lt : size G (fun _ => False) < size G (inside S t) :=
        strictly (a := f0) (fun _ a => False.elim a) ⟨s0,r0⟩ (fun a => a)
      have meets : Meets S t.R := ⟨f0,s0,r0⟩
      obtain ⟨r,d,p,b,children⟩ :=
        run.expand depth t visit (by omega) (split_possible h u meets)
      obtain ⟨f,hf,minF⟩ := minimum (inside S t) d ⟨f0,s0,r0⟩
      rcases choose_survivor h j sep u v c sk meets p with
        ⟨ux,safe,vy⟩ | ⟨uy,safe,vx⟩
      · obtain ⟨t',visit',lt',real',u',v',front'⟩ :=
          advance h j ux safe vy c sk real p b hf minF children
        exact ih h j sep visit' (by omega) (by omega) real' u' v' front'
      · obtain ⟨t',visit',lt',real',u',v',front'⟩ :=
          advance j h uy safe vx c sk real p b hf minF children
        exact Or.symm (ih j h (fun x yv xv => sep x xv yv) visit'
          (by omega) (by omega) real' u' v' front')
    · exact .inl (record_now h u visit (by omega) eq non sk)

theorem initial_intact (X : PredV V) : Intact (initial V) X := by
  refine ⟨fun _ _ => trivial, ?_, fun _ _ bad => bad⟩
  intro x y xx _ eq
  have e : x = y := eq.elim id Eq.symm
  exact e ▸ xx

-- Paper A, Lemma 4.2, pair formulation: no two distinct full components
-- of the same target can both be missed.
theorem pair_coverage (run : Run G k seen) (c : Clique G S)
    (non : ∃ x, S x) (sk : size G S ≤ k) (h : Full G S X)
    (j : Full G S Y) (sep : Apart X Y) :
    Recorded G k seen S X ∨ Recorded G k seen S Y := by
  have start : inside S (initial V) = S :=
    funext fun x => propext ⟨fun a => a.1, fun a => ⟨a, trivial⟩⟩
  obtain ⟨x, sx⟩ := non
  exact track_pair run c ⟨x,sx⟩ sk (size G S) h j sep run.start
    (by simp [start]) (by simp [start])
    (fun _ _ => trivial) (initial_intact X) (.inl (initial_intact Y)) (.inl ⟨x,sx,trivial⟩)

theorem full_eq_of_meet (h : Full G S X) (j : Full G S Y)
    (touch : Meets X Y) : X = Y := by
  have incl : ∀ {U W : PredV V}, Full G S U → Full G S W → Meets U W → Sub U W := by
    intro U W a b share
    apply a.connected W share
    intro x y _ wx uy e
    exact Classical.byContradiction (fun nw => a.away uy (b.exit wx e nw))
  obtain ⟨x, xx, yx⟩ := touch
  exact funext fun z => propext
    ⟨incl h j ⟨x, xx, yx⟩ z, incl j h ⟨x, yx, xx⟩ z⟩

theorem at_most_one_missed (run : Run G k seen) (c : Clique G S)
    (non : ∃ x, S x) (sk : size G S ≤ k) (h : Full G S X)
    (j : Full G S Y) (missX : ¬ Recorded G k seen S X)
    (missY : ¬ Recorded G k seen S Y) : X = Y := by
  by_cases meet : Meets X Y
  · exact full_eq_of_meet h j meet
  · have sep : Apart X Y := fun z x y => meet ⟨z,x,y⟩
    exact False.elim ((pair_coverage run c non sk h j sep).elim missX missY)


/- A non-vacuity check. Construct a search relation generated by one
   root and one distance function per splittable state. -/

structure Valid (G : Graph V) (t : State V) : Prop where
  sym : ∀ {x y}, t.R x → t.R y → t.same x y → t.same y x
  trans : ∀ {x y z}, t.R x → t.R y → t.R z → t.same x y → t.same y z → t.same x z
  conn : Connected (jump G t) t.R

theorem valid_start (conn : Connected G.edge (fun _ => True)) : Valid G (initial V) := by
  refine ⟨fun _ _ => Eq.symm, fun _ _ _ => Eq.trans, ?_⟩
  intro P seed step
  exact conn P seed (fun x y rx px ry e => step x y rx px ry (.inl e))

theorem inzone_swap {Z : PredV V} {x y : V} (e : InZone G t Z x y) :
    InZone G t Z y x := ⟨e.2.1, e.1, e.2.2.imp G.symm Or.symm⟩

theorem Walk.append {E : V → V → Prop} {x y z : V}
    (p : Walk E x y) (q : Walk E y z) : Walk E x z := by
  induction q with
  | start => exact p
  | step _ e ih => exact .step ih e

theorem Walk.back {Z : PredV V} {x y : V} (p : Walk (InZone G t Z) x y) :
    Walk (InZone G t Z) y x := by
  induction p with
  | start => exact .start
  | step _ e ih => exact Walk.append (.step .start (inzone_swap e)) ih

theorem valid_child (v : Valid G t) (b : BFS G t r d) :
    Valid G (child G k t d i a) := by
  let C := zone G t d i a
  have within : Sub C t.R := fun x cx => (component_sub x cx).1
  have sym : ∀ x y, C x → C y → merged G t d i x y → merged G t d i y x := by
    intro x y cx cy same
    rcases same with old | deep
    · exact .inl (v.sym (within _ cx) (within _ cy) old)
    · exact .inr ⟨component_sub y deep, deep.2.back⟩
  refine ⟨fun {x y} => sym x y, ?_, ?_⟩
  · intro x y z cx cy cz xy yz
    have rx := within _ cx
    have ry := within _ cy
    have rz := within _ cz
    change merged G t d i x y at xy
    change merged G t d i y z at yz
    change merged G t d i x z
    rcases xy with s | p <;> rcases yz with w | q
    · exact .inl (v.trans rx ry rz s w)
    · have hx : high t d (i+1) x := ⟨rx, (b.constant x y rx ry s).symm ▸ q.1.2⟩
      exact .inr ⟨hx, Walk.append (.step .start ⟨hx,q.1,.inr (.inl s)⟩) q.2⟩
    · have hy := component_sub y p
      have hz : high t d (i+1) z := ⟨rz, (b.constant y z ry rz w) ▸ hy.2⟩
      exact .inr ⟨p.1, .step p.2 ⟨hy,hz,.inr (.inl w)⟩⟩
    · exact .inr ⟨p.1, p.2.append q.2⟩
  · intro P seed step
    obtain ⟨x, cx, px⟩ := seed
    intro y cy
    change C x at cx
    change C y at cy
    have go : ∀ z, Walk (InZone G t (high t d i)) x z → C z ∧ P z := by
      intro z p
      induction p with
      | start => exact ⟨cx,px⟩
      | @step u w _ e ih =>
        have cw : C w := ⟨cx.1, .step ih.1.2 e⟩
        refine ⟨cw, step u w ih.1 ih.2 cw ?_⟩
        rcases e.2.2 with edge | same | same
        · exact .inl edge
        · exact .inr (.inl (.inl same))
        · exact .inr (.inr (.inl same))
    exact (go y (cx.2.back.append cy.2)).2

-- A path in the quotient pays only for edges between blocks. This
-- inductive relation permits redundant steps. Minimization removes them.
inductive Cost (G : Graph V) (t : State V) (r : V) : V → Nat → Prop
  | zero {x} : t.R x → t.same x r → Cost G t r x 0
  | succ {x z y n} : t.R x → t.R z → t.same x z → G.edge z y →
      Cost G t r y n → Cost G t r x (n+1)

theorem Cost.shift (v : Valid G t) {x y : V} {n : Nat}
    (rr : t.R r) (rx : t.R x) (xy : t.same x y)
    (p : Cost G t r y n) : Cost G t r x n := by
  cases p with
  | zero ry yr => exact .zero rx (v.trans rx ry rr xy yr)
  | succ ry rz yz e q => exact .succ rx rz (v.trans rx ry rz xy yz) e q

theorem distances_exist (v : Valid G t) (rr : t.R r) : ∃ d, BFS G t r d := by
  have reach : ∀ x, t.R x → ∃ n, Cost G t r x n := by
    apply v.conn (fun x => ∃ n, Cost G t r x n) ⟨r,rr,0,Cost.zero rr (t.refl r)⟩
    rintro x y rx ⟨n,p⟩ ry j
    rcases j with e | xy | yx
    · exact ⟨_,.succ ry ry (t.refl y) (G.symm e) p⟩
    · exact ⟨n,Cost.shift v rr ry (v.sym rx ry xy) p⟩
    · exact ⟨n,Cost.shift v rr ry yx p⟩
  have best : ∀ x, ∃ n, t.R x →
      Cost G t r x n ∧ ∀ m, Cost G t r x m → n ≤ m := by
    intro x
    by_cases rx : t.R x
    · obtain ⟨n, p, le⟩ := minimum (Cost G t r x) id (reach x rx)
      exact ⟨n, fun _ => ⟨p,le⟩⟩
    · exact ⟨0, fun h => False.elim (rx h)⟩
  let d := fun x => Classical.choose (best x)
  have ok (x : V) (rx : t.R x) : Cost G t r x (d x) ∧
      ∀ n, Cost G t r x n → d x ≤ n := Classical.choose_spec (best x) rx
  refine ⟨d,?_,?_,?_,?_⟩
  · intro x rx
    constructor
    · intro dx
      have p := (ok x rx).1
      rw [dx] at p
      cases p with | zero _ eq => exact eq
    · intro e
      exact Nat.eq_zero_of_le_zero ((ok x rx).2 0 (.zero rx e))
  · intro x y rx ry e
    exact (ok y ry).2 _ (.succ ry ry (t.refl y) (G.symm e) (ok x rx).1)
  · intro x rx pos
    generalize dx : d x = n at pos
    have p := (ok x rx).1
    rw [dx] at p
    cases p with
    | zero _ _ => contradiction
    | @succ _ z y m _ rz xz e q =>
      have ry : t.R y := by cases q <;> assumption
      have up := (ok y ry).2 _ q
      have down := (ok x rx).2 _ (.succ rx rz xz e (ok y ry).1)
      exact ⟨z,y,rz,xz,ry,e, by omega⟩
  · intro x y rx ry xy
    exact Nat.le_antisymm
      ((ok x rx).2 _ (Cost.shift v rr rx xy (ok y ry).1))
      ((ok y ry).2 _ (Cost.shift v rr ry (v.sym rx ry xy) (ok x rx).1))

theorem size_bound (G : Graph V) (X : PredV V) : size G X ≤ G.vertices.length :=
  List.countP_le_length

theorem max_exists (G : Graph V) (active : ∃ x, t.R x) :
    ∃ z, t.R z ∧ Maximal G t z := by
  obtain ⟨z, rz, min⟩ := minimum t.R
    (fun v => G.vertices.length - size G (label G t v)) active
  refine ⟨z,rz,?_⟩
  intro x rx
  have := min x rx
  have := size_bound G (label G t x)
  have := size_bound G (label G t z)
  omega

-- Starting outside the largest label, stop when we first see that label.
theorem first_exists (v : Valid G t) {z w : V} (rz : t.R z) (rw : t.R w)
    (diff : ¬ Sub (label G t w) (label G t z)) (m : Maximal G t z) :
    ∃ r, t.R r ∧ Maximal G t r ∧ First G t r := by
  let E := fun x y => t.R x ∧ t.R y ∧ jump G t x y ∧
    ¬ Matches (label G t x) (label G t z)
  have hit : ∃ r, t.R r ∧ Walk E w r ∧ Matches (label G t r) (label G t z) := by
    apply Classical.byContradiction
    intro no
    have visit : Sub t.R (Walk E w) := by
      apply v.conn (Walk E w) ⟨w,rw,.start⟩
      intro x y rx path ry edge
      exact .step path ⟨rx, ry, edge, fun eq => no ⟨x,rx,path,eq⟩⟩
    exact no ⟨z,rz,visit z rz,fun _ h => h,fun _ h => h⟩
  obtain ⟨r,rr,path,eq⟩ := hit
  have same : label G t r = label G t z :=
    funext fun a => propext ⟨eq.1 a,eq.2 a⟩
  refine ⟨r,rr,?_,?_⟩
  · intro x rx
    rw [same]
    exact m x rx
  · unfold First
    rw [same]
    exact ⟨w,rw,diff,path⟩

theorem pick_exists (v : Valid G t) (can : CanSplit t) (k : Nat) :
    ∃ r, Pick G k t r := by
  obtain ⟨x,_,rx,_,_⟩ := can
  by_cases start : t = initial V
  · exact ⟨x,rx,.inl start⟩
  by_cases bad : ∃ x, t.R x ∧ t.bad x
  · obtain ⟨a,ra,ba⟩ := bad
    exact ⟨a,ra,.inr (.inl ba)⟩
  obtain ⟨z,rz,m⟩ := max_exists G (t := t) ⟨x,rx⟩
  by_cases cap : size G (label G t z) = k
  · exact ⟨z,rz,.inr (.inr ⟨m,.inl cap⟩)⟩
  by_cases out : ∃ w, t.R w ∧ ¬ Sub (label G t w) (label G t z)
  · obtain ⟨w,rw,diff⟩ := out
    obtain ⟨r,rr,mr,first⟩ := first_exists v rz rw diff m
    exact ⟨r,rr,.inr (.inr ⟨mr,.inr (.inl first)⟩)⟩
  · exact ⟨z,rz,.inr (.inr ⟨m,.inr (.inr
      (fun y ry => Classical.byContradiction (fun no => out ⟨y,ry,no⟩)))⟩)⟩

-- One decision per state. Neither the target nor any full component is
-- supplied to this function. This is an existence construction, not code.
structure Decision (G : Graph V) (k : Nat) (t : State V) where
  root : V
  dist : V → Nat
  pick : Pick G k t root
  bfs : BFS G t root dist

noncomputable def select (G : Graph V) (k : Nat) (t : State V)
    (v : Valid G t) (can : CanSplit t) : Decision G k t :=
  let p := pick_exists v can k
  let r := Classical.choose p
  let hr : Pick G k t r := Classical.choose_spec p
  let b := distances_exist v hr.1
  ⟨r, Classical.choose b, hr, Classical.choose_spec b⟩

inductive Generated (G : Graph V) (k : Nat) : Nat → State V → Prop
  | start : Generated G k 0 (initial V)
  | next {n t i a} (prev : Generated G k n t) (lt : n < k)
      (v : Valid G t) (can : CanSplit t) (pos : 0 < i)
      (seed : high t (select G k t v can).dist i a) :
      Generated G k (n+1) (child G k t (select G k t v can).dist i a)

theorem generated_valid (conn : Connected G.edge (fun _ => True))
    (visit : Generated G k depth t) : Valid G t := by
  cases visit with
  | start => exact valid_start conn
  | next _ _ v can _ _ => exact valid_child v (select G k _ v can).bfs

theorem generated_run (conn : Connected G.edge (fun _ => True)) (k : Nat) :
    Run G k (Generated G k) := by
  refine ⟨.start,?_⟩
  intro n s prev lt can
  have v := generated_valid conn prev
  let p := select G k s v can
  exact ⟨p.root, p.dist, p.pick, p.bfs, fun _ _ pos seed =>
    .next prev lt v can pos seed⟩

-- The conclusion for every connected finite simple undirected graph.
-- In particular no extra root-selection or BFS-existence hypothesis remains.
theorem simultaneous_coverage (conn : Connected G.edge (fun _ => True)) (k : Nat) :
    ∃ visits : Nat → State V → Prop, Run G k visits ∧
      ∀ S X Y, Clique G S → (∃ s, S s) → size G S ≤ k →
        Full G S X → Full G S Y → X ≠ Y →
        Recorded G k visits S X ∨ Recorded G k visits S Y := by
  have run := generated_run conn k
  refine ⟨Generated G k, run, ?_⟩
  intro s x y c non small hx hy ne
  exact pair_coverage run c non small hx hy
    (fun z xz yz => ne (full_eq_of_meet hx hy ⟨z,xz,yz⟩))

/- Bridge to the ordinary pair-based definition of minimality. The initial
   blocks are singletons. Thus walks in 'side' allow ordinary edges of the
   induced graph and redundant reflexive steps. -/
def side (G : Graph V) (S : PredV V) (x : V) :=
  component G (initial V) (fun z => ¬ S z) x

variable {x y : V}

theorem side_symm (h : side G S x y) : side G S y x :=
  ⟨component_sub y h, h.2.back⟩

structure PairMinimal (G : Graph V) (S : PredV V) (x y : V) : Prop where
  left : ¬ S x
  right : ¬ S y
  cut : ¬ side G S x y
  minimal : ∀ T : PredV V, Sub T S → ¬ Sub S T → side G T x y

theorem PairMinimal.swap (h : PairMinimal G S x y) : PairMinimal G S y x :=
  ⟨h.right, h.left, fun rev => h.cut (side_symm rev),
    fun _ le lt => side_symm (h.minimal _ le lt)⟩

theorem side_connected (G : Graph V) (S : PredV V) (x : V) :
    Connected G.edge (side G S x) := by
  intro P seed step
  obtain ⟨a, xa, pa⟩ := seed
  intro b xb
  have go : ∀ z, Walk (InZone G (initial V) (fun w => ¬ S w)) a z →
      side G S x z ∧ P z := by
    intro z path
    induction path with
    | start => exact ⟨xa, pa⟩
    | @step u w _ e ih =>
      have xw : side G S x w := ⟨xa.1, .step ih.1.2 e⟩
      refine ⟨xw, ?_⟩
      rcases e.2.2 with edge | eq
      · exact step u w ih.1 ih.2 xw edge
      · have eq' : u = w := eq.elim id Eq.symm
        exact eq' ▸ ih.2
  exact (go b (xa.2.back.append xb.2)).2

theorem side_full (h : PairMinimal G S x y) : Full G S (side G S x) := by
  have self : side G S x x := ⟨h.left,.start⟩
  refine ⟨⟨x,self⟩,side_connected G S x,?_⟩
  intro v
  constructor
  · rintro ⟨nv, z, xz, zv⟩
    exact Classical.byContradiction (fun sv => nv (component_extend xz sv zv))
  · intro sv
    have absent : ¬ side G S x v := fun xv => component_sub v xv sv
    refine ⟨absent, ?_⟩
    apply Classical.byContradiction
    intro none
    let T := fun z => S z ∧ z ≠ v
    have path := h.minimal T (fun _ t' => t'.1) (fun le => (le v sv).2 rfl)
    -- Restoring v must permit a first exit from the old component.
    have stay : ∀ z, Walk (InZone G (initial V) (fun w => ¬ T w)) x z → side G S x z := by
      intro z p
      induction p with
      | start => exact self
      | @step u w _ e ih =>
        rcases e.2.2 with edge | eq
        · have nw : ¬ S w := by
            intro sw
            exact e.2.1 ⟨sw, fun wv => none ⟨u,ih,wv ▸ edge⟩⟩
          exact component_extend ih nw edge
        · have eq' : u = w := eq.elim id Eq.symm
          exact eq' ▸ ih
    exact h.cut (stay y path.2)

-- No full-component hypotheses. This theorem concerns candidate recording
-- before the reduction that removes spurious boundaries.
theorem candidate_complete (conn : Connected G.edge (fun _ => True))
    (c : Clique G S) (non : ∃ s, S s) (sk : size G S ≤ k)
    (minimal : PairMinimal G S x y) :
    Recorded G k (Generated G k) S (side G S x) ∨
    Recorded G k (Generated G k) S (side G S y) := by
  apply pair_coverage (generated_run conn k) c non sk
    (side_full minimal) (side_full minimal.swap)
  intro z xz yz
  exact minimal.cut ⟨minimal.left, xz.2.append yz.2.back⟩


-- The semantic union of all exact block labels at a call.
def labelUnion (G : Graph V) (t : State V) : PredV V :=
  fun v => ∃ u, t.R u ∧ label G t u v

theorem union_boundary (G : Graph V) (t : State V) :
    labelUnion G t = Boundary G t.R := by
  apply funext
  intro v
  apply propext
  constructor
  · rintro ⟨_, _, nv, x, rx, _, e⟩
    exact ⟨nv, x, rx, e⟩
  · rintro ⟨nv, x, rx, e⟩
    exact ⟨x,rx,nv,x,rx,t.refl x,e⟩

-- A statement phrased directly in terms of the label union before
-- clique filtering. No distinguished separator enters the root policy.
theorem captures_labels (conn : Connected G.edge (fun _ => True))
    (c : Clique G S) (non : ∃ s, S s) (sk : size G S ≤ k)
    (minimal : PairMinimal G S x y) :
    ∃ n t, Generated G k n t ∧ n ≤ size G S ∧
      (t.R = side G S x ∨ t.R = side G S y) ∧
      (∀ u, t.R u → ¬ t.bad u) ∧ labelUnion G t = S ∧
      1 ≤ size G (labelUnion G t) ∧ size G (labelUnion G t) ≤ k := by
  have target : ∃ Z, (Z = side G S x ∨ Z = side G S y) ∧
      Recorded G k (Generated G k) S Z := by
    rcases candidate_complete conn c non sk minimal with a | b
    · exact ⟨_, .inl rfl, a⟩
    · exact ⟨_, .inr rfl, b⟩
  obtain ⟨Z, which, n, t, visit, depthBound, eq, clean, boundary, _, _⟩ := target
  have same : labelUnion G t = S :=
    (union_boundary G t).trans (funext fun a => propext (boundary a))
  refine ⟨n,t,visit,depthBound,eq.symm ▸ which,clean,same,?_⟩
  obtain ⟨s, hs⟩ := non
  have pos : size G (fun _ => False) < size G S :=
    strictly (a := s) (fun _ f' => False.elim f') hs (fun h => h)
  rw [same]
  omega

end CliqueCoverage

#print axioms CliqueCoverage.root_boundary
#print axioms CliqueCoverage.layer_distance
#print axioms CliqueCoverage.preserve
#print axioms CliqueCoverage.at_most_one_missed
#print axioms CliqueCoverage.generated_run
#print axioms CliqueCoverage.simultaneous_coverage
#print axioms CliqueCoverage.candidate_complete
#print axioms CliqueCoverage.captures_labels
