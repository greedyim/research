import Traversal
import Readout
import Solution
namespace CliqueCoverage.Engine
set_option autoImplicit false
variable {N k : Nat} {G : Graph (Fin N)} {S T A : PredV (Fin N)}
  {xs ys : Row N} {x y : Fin N} {cs : List (Row N)}

theorem uniq {α : Type} [DecidableEq α] (l : List α) :
    (dedup l).Nodup ∧ ∀ x, x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih =>
    rw [dedup]; dsimp only; split
    · rename_i h
      refine ⟨ih.1,?_⟩
      intro x
      rw [List.mem_cons,← ih.2]
      exact ⟨Or.inr,fun hx => hx.elim (fun e => e.symm ▸ h) id⟩
    · rename_i h
      exact ⟨List.nodup_cons.mpr ⟨h,ih.1⟩,by simp [ih.2]⟩

theorem norm (G : Graph (Fin N)) (xs : Row N) :
    normalize G xs = cutList (asSet xs) G.vertices := by
  apply List.filter_congr
  intro x _
  by_cases h : x ∈ xs <;> simp [asSet,h]

theorem mem_cutList (G : Graph (Fin N)) (S : PredV (Fin N)) :
    asSet (cutList S G.vertices) = S :=
  funext fun _x => propext (mem_cut.trans ⟨And.right,fun h => ⟨G.covers _,h⟩⟩)

theorem reconnect (le : Sub T S) (p : side G S x y) : side G T x y := by
  refine ⟨fun h => p.1 (le x h),?_⟩
  have path := p.2
  clear p
  induction path with
  | start => exact .start
  | step _ e ih => exact .step ih ⟨fun h => e.1 (le _ h),fun h => e.2.1 (le _ h),e.2.2⟩

theorem restore_iff :
    PairMinimal G S x y ↔ ¬ S x ∧ ¬ S y ∧ ¬ side G S x y ∧
      ∀ z, S z → side G (fun a => S a ∧ a ≠ z) x y := by
  constructor
  · intro h
    exact ⟨h.left,h.right,h.cut,fun z hz =>
      h.minimal _ (fun _ e => e.1) (fun le => (le z hz).2 rfl)⟩
  · rintro ⟨nx,ny,c,r⟩
    refine ⟨nx,ny,c,?_⟩
    intro U le lt
    obtain ⟨z,h⟩ := Classical.not_forall.mp lt
    have hz := Classical.byContradiction (p := S z) fun n => h (fun e => False.elim (n e))
    exact reconnect (T := U) (fun a ha => ⟨le a ha,fun eq => h (fun _ => eq ▸ ha)⟩) (r z hz)

variable [DecidableRel G.edge]

omit [DecidableRel G.edge] in
theorem keys_spec (v : View G) (A : Row N) (c : Fin N) :
    c ∈ v.keys A ↔ ∃ x ∈ A, x ∉ v.cut ∧ v.color x = c := by
  simp [View.keys,v.live_iff,and_assoc]

def TouchAll (G : Graph (Fin N)) (S : PredV (Fin N)) (x : Fin N) :=
  ∀ z, S z → ∃ u, side G S x u ∧ G.edge u z

theorem full_iff (v : View G) (nx : x ∉ v.cut) :
    fullColor G v (v.color x) = true ↔ TouchAll G (asSet v.cut) x := by
  simp only [fullColor,List.all_eq_true,List.any_eq_true,G.covers,true_and,
    Bool.and_eq_true,v.live_iff,decide_eq_true_eq]
  constructor
  · intro h z hz
    obtain ⟨y,⟨ny,eq⟩,e⟩ := h z hz
    exact ⟨y,(v.path _ _ nx ny).mp eq.symm,e⟩
  · intro h z hz
    obtain ⟨y,p,e⟩ := h z hz
    have ny : y ∉ v.cut := component_sub y p
    exact ⟨y,⟨ny,((v.path _ _ nx ny).mpr p).symm⟩,e⟩

omit [DecidableRel G.edge] in
theorem pair_full :
    PairMinimal G S x y ↔ ¬ S x ∧ ¬ S y ∧ ¬ side G S x y ∧ TouchAll G S x ∧ TouchAll G S y := by
  constructor
  · intro p
    exact ⟨p.left,p.right,p.cut,fun z h => (((side_full p).boundary z).mpr h).2,
      fun z h => (((side_full p.swap).boundary z).mpr h).2⟩
  · rintro ⟨nx,ny,cut,fx,fy⟩
    refine restore_iff.mpr ⟨nx,ny,cut,?_⟩
    intro z hz
    obtain ⟨u,p,e⟩ := fx z hz
    obtain ⟨w,r,edge⟩ := fy z hz
    let T := fun a => S a ∧ a ≠ z
    have sub : Sub T S := fun _ h => h.1
    have inZ : ¬ T z := fun h => h.2 rfl
    have xz : side G T x z := component_extend (reconnect sub p) inZ e
    have yz : side G T y z := component_extend (reconnect sub r) inZ edge
    exact ⟨xz.1,xz.2.append yz.2.back⟩

theorem full_member (v : View G) (c : Fin N) :
    c ∈ (v.keys G.vertices).filter (fullColor G v) ↔
      ∃ x, x ∉ v.cut ∧ v.color x = c ∧ TouchAll G (asSet v.cut) x := by
  rw [List.mem_filter,keys_spec]
  constructor
  · rintro ⟨⟨x,_,nx,rfl⟩,f⟩
    exact ⟨x,nx,rfl,(full_iff v nx).mp f⟩
  · rintro ⟨x,nx,rfl,f⟩
    exact ⟨⟨x,G.covers x,nx,rfl⟩,(full_iff v nx).mpr f⟩

theorem two_iff (v : View G) :
    hasTwo G v = true ↔ ∃ x y, PairMinimal G (asSet v.cut) x y := by
  simp only [hasTwo,List.any_eq_true,full_member,decide_eq_true_eq]
  constructor
  · rintro ⟨c,⟨x,nx,rfl,fx⟩,d,⟨y,ny,rfl,fy⟩,ne⟩
    exact ⟨x,y,pair_full.mpr ⟨nx,ny,fun p => ne ((v.path _ _ nx ny).mpr p),fx,fy⟩⟩
  · rintro ⟨x,y,p⟩
    obtain ⟨nx,ny,cut,fx,fy⟩ := pair_full.mp p
    exact ⟨_,⟨x,nx,rfl,fx⟩,_,⟨y,ny,rfl,fy⟩,fun e => cut ((v.path _ _ nx ny).mp e)⟩

theorem tested_eq (net : Network G) (k : Nat) (rows : List (Row N)) :
    (((rows.filter (boundedClique G k)).map (view net)).filter (hasTwo G)).map View.cut =
      rows.filter (fun xs => boundedClique G k xs && hasTwo G (view net xs)) := by
  induction rows with
  | nil => rfl
  | cons x rows ih =>
    cases h : boundedClique G k x <;> cases p : hasTwo G (view net x) <;>
      simp only [List.filter_cons,h,p,Bool.true_and,Bool.false_and,Bool.false_eq_true,
        ite_true,ite_false,List.map_cons,ih] <;> rfl

theorem cuts_exact (conn : Connected G.edge (fun _ => True)) (s : Fin N) (k : Nat) :
    let out := (tested G (levelLaw N) k conn s).map View.cut
    out.Nodup ∧ ∀ row, row ∈ out ↔ ∃ S, Target G k S ∧ cutList S G.vertices = row := by
  simp only [tested,tested_eq]
  refine ⟨List.Pairwise.filter _ (uniq _).1,?_⟩
  intro r
  rw [List.mem_filter,(uniq _).2,List.mem_map,Bool.and_eq_true,two_iff]
  have small : boundedClique G k r = true ↔ Small G k (asSet r) := by
    simp only [boundedClique,decide_eq_true_eq,cardinal_eq,Small,Clique]
  rw [small]
  change (_ ∧ Target G k (asSet r)) ↔ _
  constructor
  · rintro ⟨⟨xs,_,rfl⟩,ok⟩
    rw [norm,mem_cutList] at ok
    exact ⟨asSet xs,ok,(norm _ _).symm⟩
  · rintro ⟨S,ok,rfl⟩
    obtain ⟨x,y,h⟩ := ok.2
    obtain ⟨xs,m,e⟩ := all_candidates conn s ok.1.1 (nonempty_cut conn h) ok.1.2 h
    have eq : asSet xs = S := funext fun z => propext (e z)
    exact ⟨⟨xs,m,by rw [norm,eq]⟩,by rw [mem_cutList]; exact ok⟩

omit [DecidableRel G.edge] in
theorem split_sound {v : View G} (m : xs ∈ v.split ys) :
    Sub (asSet xs) (asSet ys) ∧
    ∀ x y, x ∈ xs → y ∈ xs → x ∉ v.cut → y ∉ v.cut → side G (asSet v.cut) x y := by
  unfold View.split at m
  dsimp only at m
  split at m
  · rename_i empty
    have eq := List.isEmpty_iff.mp empty
    obtain rfl := List.mem_singleton.mp m
    refine ⟨subset_self,?_⟩
    intro x _ hx _ nx _
    have mem := (keys_spec v _ (v.color x)).mpr ⟨x,hx,nx,rfl⟩
    simp [eq] at mem
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
    have inPart (z) : z ∈ v.part ys c ↔ z ∈ ys ∧ (z ∈ v.cut ∨ v.color z = c) := by
      simp [View.part,v.mark]
    refine ⟨fun z hz => ((inPart z).mp hz).1,?_⟩
    intro x y hx hy nx ny
    exact (v.path _ _ nx ny).mp ((((inPart x).mp hx).2.resolve_left nx).trans
      (((inPart y).mp hy).2.resolve_left ny).symm)

omit [DecidableRel G.edge] in
theorem split_cover (v : View G) (sub : Sub A (asSet ys))
    (one : ∀ x y, A x → A y → x ∉ v.cut → y ∉ v.cut → side G (asSet v.cut) x y) :
    ∃ xs ∈ v.split ys, Sub A (asSet xs) := by
  unfold View.split
  dsimp only
  split
  · exact ⟨ys,List.mem_cons_self,sub⟩
  · rename_i non
    have ex : ∃ c ∈ v.keys ys, ∀ y, A y → y ∉ v.cut → v.color y = c := by
      by_cases p : ∃ x, A x ∧ x ∉ v.cut
      · obtain ⟨x,ax,nx⟩ := p
        exact ⟨_,(keys_spec v _ _).mpr ⟨x,sub _ ax,nx,rfl⟩,
          fun y ay ny => (v.path _ _ ny nx).mpr (one y x ay ax ny nx)⟩
      · obtain ⟨c,m⟩ := List.exists_mem_of_ne_nil _ (fun e => non (List.isEmpty_iff.mpr e))
        exact ⟨c,m,fun y ay ny => False.elim (p ⟨y,ay,ny⟩)⟩
    obtain ⟨c,m,h⟩ := ex
    refine ⟨_,List.mem_map.mpr ⟨c,m,rfl⟩,?_⟩
    intro y ay
    simp only [asSet,View.part,List.mem_filter,Bool.or_eq_true,v.mark,decide_eq_true_eq]
    exact ⟨sub y ay,Classical.or_iff_not_imp_left.mpr (h y ay)⟩

def Stable (G : Graph (Fin N)) (cs : List (Row N)) (A : PredV (Fin N)) :=
  ∀ xs ∈ cs, ∀ x y, A x → A y → x ∉ xs → y ∉ xs → side G (asSet xs) x y

variable {vs : List (View G)}
omit [DecidableRel G.edge] in
theorem piece_sound (h : xs ∈ pieces G vs) : Stable G (vs.map View.cut) (asSet xs) := by
  induction vs generalizing xs with
  | nil => intro y m; cases m
  | cons v vs ih =>
    rw [pieces,(uniq _).2,List.mem_flatMap] at h
    obtain ⟨r,m,p⟩ := h
    obtain ⟨sub,safe⟩ := split_sound p
    intro cut mc x y hx hy
    rcases List.mem_cons.mp mc with eq | tail
    · subst cut; exact safe x y hx hy
    · exact ih m cut tail x y (sub _ hx) (sub _ hy)

omit [DecidableRel G.edge] in
theorem piece_cover (h : Stable G (vs.map View.cut) A) :
    ∃ xs ∈ pieces G vs, Sub A (asSet xs) := by
  induction vs with
  | nil => exact ⟨G.vertices,List.mem_cons_self,fun _ _ => G.covers _⟩
  | cons v vs ih =>
    obtain ⟨r,m,sub⟩ := ih (fun x mx => h x (List.mem_cons_of_mem _ mx))
    obtain ⟨xs,mx,s⟩ := split_cover v sub (h _ List.mem_cons_self)
    exact ⟨xs,(uniq _).2 xs |>.mpr (List.mem_flatMap.mpr ⟨r,m,mx⟩),s⟩

omit [DecidableRel G.edge] in
theorem stable_iff (cspec : ∀ r, r ∈ cs ↔ ∃ S, Target G k S ∧ cutList S G.vertices = r) :
    Stable G cs A ↔ Safe G k A := by
  constructor
  · intro h x y ax ay S sm nx ny
    apply Classical.byContradiction
    intro cut
    obtain ⟨T,st,m⟩ := shrink_cut sm nx ny cut
    have ok := h _ ((cspec _).mpr ⟨T,⟨st,x,y,m⟩,rfl⟩) x y ax ay
    have e := mem_cutList G T
    change (¬ asSet _ x) → (¬ asSet _ y) → _ at ok
    rw [e] at ok
    exact m.cut (ok m.left m.right)
  · intro h r mr x y ax ay
    obtain ⟨T,t,rfl⟩ := (cspec r).mp mr
    change (¬ asSet _ x) → (¬ asSet _ y) → _
    rw [mem_cutList]
    exact h x y ax ay _ t.1

omit [DecidableRel G.edge] in
theorem maximal_spec
    (cspec : ∀ r, r ∈ vs.map View.cut ↔ ∃ S, Target G k S ∧ cutList S G.vertices = r) :
    ∀ r, r ∈ dedup ((maximalRows (pieces G vs)).map (normalize G)) ↔
      ∃ A, Atom G k A ∧ cutList A G.vertices = r := by
  intro r
  rw [(uniq _).2,List.mem_map]
  constructor
  · rintro ⟨xs,h,rfl⟩
    obtain ⟨m,test⟩ := List.mem_filter.mp h
    refine ⟨asSet xs,⟨(stable_iff cspec).mp (piece_sound m),?_⟩,(norm _ _).symm⟩
    intro B safe le
    obtain ⟨ys,my,sub⟩ := piece_cover ((stable_iff cspec).mpr safe)
    exact fun z bz => of_decide_eq_true test ys my (le.chain sub) z (sub z bz)
  · rintro ⟨A,⟨safe,maxA⟩,rfl⟩
    obtain ⟨xs,m,sub⟩ := piece_cover ((stable_iff cspec).mpr safe)
    have eq := sub.eq (maxA _ ((stable_iff cspec).mp (piece_sound m)) sub)
    refine ⟨xs,List.mem_filter.mpr ⟨m,decide_eq_true ?_⟩,by rw [norm,← eq]⟩
    intro ys my le
    have bigger : Sub (asSet xs) (asSet ys) := le
    exact (maxA _ ((stable_iff cspec).mp (piece_sound my)) (sub.chain bigger)).chain sub

theorem output (conn : Connected G.edge (fun _ => True)) (s : Fin N) (k : Nat) :
    let out := solve G (levelLaw N) k conn s
    out.1.Nodup ∧ out.2.Nodup ∧
    (∀ r, r ∈ out.1 ↔ ∃ S, Paper.Target G.vertices G.edge k S ∧ cutList S G.vertices = r) ∧
    (∀ r, r ∈ out.2 ↔ ∃ A, Paper.Atom G.vertices G.edge k A ∧ cutList A G.vertices = r) := by
  obtain ⟨nd,eq⟩ := cuts_exact conn s k
  refine ⟨nd,(uniq _).1,?_,?_⟩
  · simpa only [solve,Release.target_iff conn] using eq
  · simpa only [solve,Release.atom_iff] using maximal_spec eq

end CliqueCoverage.Engine
