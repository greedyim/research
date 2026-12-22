import Chooser
import WaveProof
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N q k : Nat} {G : Graph (Fin N)} {t : State (Fin N)} {a : Adj q}
  {b : Layout G t a} {l : Labels N q}

theorem painted (bit : Bool) (xs : List (Fin N)) (buf : Vector Bool N) (y : Fin N) :
    (paint bit xs buf)[y.val] = if y ∈ xs then bit else buf[y.val] := by
  induction xs generalizing buf with
  | nil => simp [paint]
  | cons x xs ih =>
    rw [paint,ih,Vector.getElem_set]
    by_cases h : y = x
    · subst y; simp
    · have ne : x.val ≠ y.val := fun g => h (Fin.ext g.symm)
      simp [h,ne]

theorem restored (xs : List (Fin N)) :
    paint false xs (paint true xs (Vector.replicate N false)) = Vector.replicate N false := by
  apply Vector.ext
  intro i hi
  have e := painted false xs (paint true xs (Vector.replicate N false)) ⟨i,hi⟩
  rw [painted true,Vector.getElem_replicate] at e
  rw [Vector.getElem_replicate]
  split at e <;> exact e

theorem marked (xs ys : List (Fin N)) :
    covered (paint true xs (Vector.replicate N false)) ys = true ↔
      ∀ y ∈ ys, y ∈ xs := by
  simp [covered,List.all_eq_true,painted]

theorem best_le (score : Fin q → Nat) (xs : List (Fin q)) (r : Fin q) :
    score (best score xs r) ≤ score r ∧
    ∀ x ∈ xs, score (best score xs r) ≤ score x := by
  induction xs generalizing r with
  | nil => simp [best]
  | cons x xs ih =>
    rw [best]
    split
    · rename_i less
      obtain ⟨f,g⟩ := ih x
      exact ⟨Nat.le_trans f (Nat.le_of_lt less),fun y m => (List.mem_cons.mp m).elim
        (fun eq => eq.symm ▸ f) (g y)⟩
    · rename_i ge
      obtain ⟨f,g⟩ := ih r
      refine ⟨f,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|h
      · omega
      · exact g y h

theorem cheapest (score : Fin q → Nat) (r x : Fin q) :
    score (best score (List.finRange q) r) ≤ score x :=
  (best_le score _ r).2 x (List.mem_finRange x)

def Ready (l : Labels N q) := ∀ x : Fin q, l[x.val] ≠ none

theorem card (h : Encodes b l) (ready : Ready l) (x : Fin N) (rx : t.R x) :
    (row l (b.id x)).length = size G (label G t x) := by
  classical
  unfold size tally
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (h.unique _) (List.Pairwise.filter _ G.nodup)).mpr
  intro y
  simp [h.exactRow x rx (ready _),G.covers]

theorem card_rep (h : Encodes b l) (ready : Ready l) (x : Fin q) :
    (row l x).length = size G (label G t (b.rep x)) := by
  simpa only [b.sectionID] using card h ready _ (b.inside x)

theorem row_bound (h : Encodes b l) (x : Fin q) : (row l x).length ≤ N := by
  have perm : (row l x).Perm ((List.finRange N).filter (fun y => decide (y ∈ row l x))) := by
    apply (List.perm_ext_iff_of_nodup (h.unique _) (List.Pairwise.filter _ (List.nodup_finRange N))).mpr
    intro y; simp
  rw [perm.length_eq]
  simpa using List.length_filter_le (fun y => decide (y ∈ row l x)) (List.finRange N)

theorem big_max (h : Encodes b l) (ready : Ready l) (seed : Fin q) :
    Maximal G t (b.rep (biggest l seed)) := by
  intro x rx
  rw [← card h ready _ rx,← card_rep h ready]
  have le : N - (row l (biggest l seed)).length ≤ N - (row l (b.id x)).length :=
    cheapest (fun i => N - (row l i).length) seed (b.id x)
  have := row_bound h (b.id x)
  omega

theorem mask_sub (h : Encodes b l) (ready : Ready l) (p : Fin q)
    (x : Fin N) (rx : t.R x) :
    covered (paint true (row l p) (Vector.replicate N false)) (row l (b.id x)) = true ↔
    Sub (label G t x) (label G t (b.rep p)) := by
  have hp := h.exactRow _ (b.inside p) (ready _)
  rw [b.sectionID] at hp
  rw [marked]
  simp only [h.exactRow _ rx (ready _),hp,Sub]

theorem eq_label {X Y : PredV (Fin N)} (sub : Sub X Y) (eq : size G X = size G Y) :
    X = Y := by
  funext y; apply propext
  refine ⟨sub y,fun hy => Classical.byContradiction fun no => ?_⟩
  exact (Nat.ne_of_lt (strictly (G := G) sub hy no)) eq

-- A shortest approach to a label may first touch a different member of
-- the chosen block. Keep that endpoint as the witness in the original graph.
theorem first_block {d : Fin N → Nat} {w r : Fin N}
    (v : Valid G t) (rw' : t.R w) (rr : t.R r) (m : Maximal G t r)
    (diff : ¬ Sub (label G t w) (label G t r)) (f : BFS G t w d)
    (near : ∀ x, t.R x → label G t x = label G t r → d r ≤ d x) (k : Nat) :
    ∃ u, t.same r u ∧ Pick G k t u := by
  let E := fun x y => t.R x ∧ t.R y ∧ jump G t x y ∧
    ¬ Matches (label G t x) (label G t r)
  have no (x : Fin N) (rx : t.R x) (lt : d x < d r) :
      ¬ Matches (label G t x) (label G t r) := by
    intro pair
    exact Nat.not_le_of_lt lt (near x rx (funext fun y => propext ⟨pair.1 y,pair.2 y⟩))
  have go (n : Nat) : ∀ x, t.R x → d x = n → n ≤ d r →
      ∃ u, t.R u ∧ t.same x u ∧ Walk E w u := by
    induction n with
    | zero =>
      exact fun x rx eq _ => ⟨w,rw',(f.zero _ rx).mp eq,.start⟩
    | succ n ih =>
      intro x rx eq le
      obtain ⟨z,y,rz,xz,ry,e,p⟩ := f.pred x rx (by omega)
      obtain ⟨u,ru,yu,path⟩ := ih y ry (by omega) (by omega)
      have dy := f.constant y u ry ru yu
      have step : Walk E w y := .step path ⟨ru,ry,.inr (.inr yu),no u ru (by omega)⟩
      exact ⟨z,rz,xz,.step step ⟨ry,rz,.inl (G.symm e),no y ry (by omega)⟩⟩
  obtain ⟨u,ru,ru',path⟩ := go _ r rr rfl (Nat.le_refl _)
  have eq : label G t u = label G t r := by
    funext y; apply propext
    constructor
    · rintro ⟨ny,x,rx,ux,e⟩
      exact ⟨ny,x,rx,v.trans rr ru rx ru' ux,e⟩
    · rintro ⟨ny,x,rx,rx',e⟩
      exact ⟨ny,x,rx,v.trans ru rr rx (v.sym rr ru ru') rx',e⟩
  refine ⟨u,ru',ru,.inr (.inr ⟨?_,.inr (.inl ?_)⟩)⟩
  · unfold Maximal; rw [eq]; exact m
  · unfold First; rw [eq]; exact ⟨w,rw',diff,path⟩

variable (l : Labels N q)
def mask (p : Fin q) := paint true (row l p) (Vector.replicate N false)
variable {l : Labels N q}

theorem near_formula (h : Encodes b l) (ready : Ready l) (p : Fin q)
    (w : Wave q) (x : Fin N) (rx : t.R x) :
    nearKey l (mask l p) p w (b.id x) =
      @ite Nat (label G t x = label G t (b.rep p)) (Classical.propDecidable _)
        (distance w (b.id x)) (distance w p + 1) := by
  unfold nearKey mask
  split
  · rename_i hit
    have sub := (mask_sub h ready p x rx).mp hit.2
    have eq := hit.1
    rw [card h ready x rx, card_rep h ready] at eq
    exact (ite_eq_left (eq_label sub eq)).symm
  · rename_i miss
    apply Eq.symm
    apply ite_eq_right
    intro eq
    apply miss
    rw [card h ready x rx,card_rep h ready,mask_sub h ready p x rx,eq]
    exact ⟨rfl,fun _ e => e⟩

def Admissible (b : Layout G t a) (k : Nat) (i : Fin q) :=
  ∃ u, b.id u = i ∧ Pick G k t u

theorem nearest (h : Encodes b l) (ready : Ready l) (v : Valid G t) (k : Nat)
    (p x : Fin q) (m : Maximal G t (b.rep p))
    (out : ¬ covered (mask l p) (row l x) = true) :
    Admissible b k (best (nearKey l (mask l p) p (bfs a x)) (List.finRange q) p) := by
  let w := bfs a x
  let score := nearKey l (mask l p) p w
  let j := best score (List.finRange q) p
  have key (i : Fin q) : score i =
      @ite Nat (label G t (b.rep i) = label G t (b.rep p)) (Classical.propDecidable _)
        (distance w i) (distance w p + 1) := by
    simpa only [b.sectionID] using near_formula h ready p w _ (b.inside i)
  have le (i) : score j ≤ score i := cheapest score p i
  have same : label G t (b.rep j) = label G t (b.rep p) := by
    have low := le p
    rw [key j,key p,ite_eq_left rfl] at low
    split at low
    · assumption
    · omega
  have bound (z) (rz : t.R z) (eq : label G t z = label G t (b.rep j)) :
      distance w (b.id (b.rep j)) ≤ distance w (b.id z) := by
    have low := le (b.id z)
    rw [key j,ite_eq_left same] at low
    unfold score at low
    rw [near_formula h ready p w z rz,ite_eq_left (eq.trans same)] at low
    rw [b.sectionID]
    exact low
  have diff : ¬ Sub (label G t (b.rep x)) (label G t (b.rep j)) := by
    rw [same,← mask_sub h ready p _ (b.inside x),b.sectionID]
    exact out
  have mx : Maximal G t (b.rep j) := by unfold Maximal; rw [same]; exact m
  have f := (layout_bfs b v (b.inside x)).1
  simp only [b.sectionID] at f
  obtain ⟨u,eq,pick⟩ := first_block v (b.inside x) (b.inside j) mx diff f bound k
  exact ⟨u,((b.same _ _ (b.inside j) pick.1).mp eq).symm.trans (b.sectionID _),pick⟩

theorem chosen (h : Encodes b l) (v : Valid G t) (k : Nat) (seed : Fin q) :
    let c := choose k a l seed (Vector.replicate N false)
    Admissible b k c.root ∧ c.scratch = Vector.replicate N false ∧
    (c.visits = 0 ∨ c.visits = q + slots a (List.finRange q)) := by
  unfold choose
  split
  · rename_i x hit
    have hx := List.find?_some hit
    have bad := (h.forbidden x).mp (Option.isNone_iff_eq_none.mp hx)
    exact ⟨⟨b.rep x,b.sectionID _,b.inside _,.inr (.inl bad)⟩,rfl,.inl rfl⟩
  · rename_i clear
    have ready : Ready l := by
      intro x none
      have miss := List.find?_eq_none.mp clear x (List.mem_finRange _)
      simp [none] at miss
    let p := biggest l seed
    have m := big_max h ready seed
    dsimp only
    split
    · rename_i cap
      rw [card_rep h ready] at cap
      exact ⟨⟨b.rep p,b.sectionID _,b.inside _,.inr (.inr ⟨m,.inl cap⟩)⟩,rfl,.inl rfl⟩
    · split
      · rename_i all
        have sub (y) (ry : t.R y) : Sub (label G t y) (label G t (b.rep p)) := by
          apply (mask_sub h ready p y ry).mp
          have ok := List.find?_eq_none.mp all (b.id y) (List.mem_finRange _)
          simpa [p] using ok
        exact ⟨⟨b.rep p,b.sectionID _,b.inside _,.inr (.inr ⟨m,.inr (.inr sub)⟩)⟩,
          restored _,.inl rfl⟩
      · rename_i x hit
        have out : ¬ covered (mask l p) (row l x) = true := by
          have yes := List.find?_some hit
          exact fun eq => by unfold mask at eq; dsimp only [p] at eq; simp [eq] at yes
        have c := (layout_bfs b v (b.inside x)).2.2
        rw [b.sectionID] at c
        exact ⟨nearest h ready v k p x m out,restored _,.inr c⟩

theorem decision (h : Encodes b l) (v : Valid G t) (k : Nat) (seed : Fin q) :
    let o := decideCall k a l seed (Vector.replicate N false)
    (∃ r, b.id r = o.root ∧ Pick G k t r ∧ BFS G t r (fun x => distance o.wave (b.id x))) ∧
    (∀ j : Fin q, o.wave.dist[j.val] ≠ none) ∧ o.scratch = Vector.replicate N false ∧
    (o.visits = q + slots a (List.finRange q) ∨
      o.visits = 2 * (q + slots a (List.finRange q))) := by
  obtain ⟨⟨r,eq,p⟩,scratch,cost⟩ := chosen h v k seed
  obtain ⟨f,all,c⟩ := layout_bfs b v p.1
  rw [eq] at f all c
  refine ⟨⟨r,eq,p,f⟩,all,scratch,?_⟩
  dsimp only [decideCall]
  rw [c]
  rcases cost with z|twice
  · exact .inl (by rw [z,Nat.zero_add])
  · exact .inr (by rw [twice,Nat.two_mul])

end CliqueCoverage.Engine
