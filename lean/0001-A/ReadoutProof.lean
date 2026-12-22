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

theorem reach (S : PredV (Fin N)) [DecidablePred S] (x y) :
    y ∈ remaining G S x ↔ side G S x y := by
  letI : DecidableRel (InZone G (initial (Fin N)) (fun y => ¬ S y)) := fun _ _ => by
    unfold InZone jump initial; infer_instance
  unfold remaining side component
  dsimp only
  split
  · rename_i h; simp [h]
  · rename_i h
    exact ⟨fun m => ⟨h,flood_sound m⟩,fun p => flood_complete p.2⟩

theorem accepted (G : Graph (Fin N)) [DecidableRel G.edge] (k) (xs : Row N) :
    accept G k xs = true ↔ Target G k (asSet xs) := by
  unfold accept
  simp only [decide_eq_true_eq,Vector.getElem_ofFn,Fin.eta,reach,cardinal_eq,
    Target,Small,Clique,restore_iff,and_assoc]

theorem cuts_exact (conn : Connected G.edge (fun _ => True)) (s : Fin N) (k : Nat) :
    let out := cuts G (levelLaw N) k conn s
    out.Nodup ∧ ∀ row, row ∈ out ↔ ∃ S, Target G k S ∧ cutList S G.vertices = row := by
  refine ⟨List.Pairwise.filter _ (uniq _).1,?_⟩
  intro r
  unfold cuts
  rw [List.mem_filter,(uniq _).2,List.mem_map,accepted]
  constructor
  · rintro ⟨⟨xs,_,rfl⟩,ok⟩
    rw [norm,mem_cutList] at ok
    exact ⟨asSet xs,ok,(norm _ _).symm⟩
  · rintro ⟨S,ok,rfl⟩
    obtain ⟨x,y,h⟩ := ok.2
    obtain ⟨xs,m,e⟩ := all_candidates conn s ok.1.1 (nonempty_cut conn h) ok.1.2 h
    have eq : asSet xs = S := funext fun z => propext (e z)
    exact ⟨⟨xs,m,by rw [norm,eq]⟩,by rw [mem_cutList]; exact ok⟩

theorem piece_iff : xs ∈ pieces G (ys :: cs) ↔
    ∃ x, ∃ r ∈ pieces G cs, xs = r.filter (fun y => decide
      (y ∈ ys ∨ y ∈ @remaining _ G _ (asSet ys) (fun z =>
        inferInstanceAs (Decidable (z ∈ ys))) x)) := by
  rw [pieces]
  simp only [(uniq _).2,List.mem_flatMap,G.covers,true_and,List.mem_map,eq_comm]

def Stable (G : Graph (Fin N)) (cs : List (Row N)) (A : PredV (Fin N)) :=
  ∀ xs ∈ cs, ∀ x y, A x → A y → x ∉ xs → y ∉ xs → side G (asSet xs) x y

local instance rowDec (xs : Row N) : DecidablePred (asSet xs) := fun y => inferInstanceAs (Decidable (y ∈ xs))

theorem piece_sound (h : xs ∈ pieces G cs) : Stable G cs (asSet xs) := by
  induction cs generalizing xs with
  | nil => intro y m; cases m
  | cons ys cs ih =>
    obtain ⟨z,r,m,rfl⟩ := piece_iff.mp h
    intro cut mc x y hx hy nx ny
    obtain ⟨xr,hit⟩ := List.mem_filter.mp hx
    obtain ⟨yr,hit'⟩ := List.mem_filter.mp hy
    rcases List.mem_cons.mp mc with rfl|tail
    · have zx := (reach (G := G) (asSet cut) z x).mp ((of_decide_eq_true hit).resolve_left nx)
      have zy := (reach (G := G) (asSet cut) z y).mp ((of_decide_eq_true hit').resolve_left ny)
      exact ⟨nx,zx.2.back.append zy.2⟩
    · exact ih m cut tail x y xr yr nx ny

theorem piece_cover (s : Fin N) (h : Stable G cs A) :
    ∃ xs ∈ pieces G cs, Sub A (asSet xs) := by
  induction cs with
  | nil => exact ⟨G.vertices,List.mem_cons_self,fun x _ => G.covers x⟩
  | cons ys cs ih =>
    obtain ⟨r,m,sub⟩ := ih (fun x mx => h x (List.mem_cons_of_mem _ mx))
    have pivot : ∃ x, ∀ y, A y → y ∉ ys → side G (asSet ys) x y := by
      by_cases e : ∃ x, A x ∧ x ∉ ys
      · obtain ⟨x,ax,nx⟩ := e
        exact ⟨x,fun y ay ny => h ys List.mem_cons_self x y ax ay nx ny⟩
      · exact ⟨s,fun y ay ny => False.elim (e ⟨y,ay,ny⟩)⟩
    obtain ⟨x,p⟩ := pivot
    refine ⟨_,piece_iff.mpr ⟨x,r,m,rfl⟩,?_⟩
    intro y ay
    refine List.mem_filter.mpr ⟨sub y ay,decide_eq_true ?_⟩
    by_cases hit : y ∈ ys
    · exact .inl hit
    · exact .inr ((reach (G := G) (asSet ys) x y).mpr (p y ay hit))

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

theorem maximal_spec (s : Fin N)
    (cspec : ∀ r, r ∈ cs ↔ ∃ S, Target G k S ∧ cutList S G.vertices = r) :
    ∀ r, r ∈ dedup ((maximalRows (pieces G cs)).map (normalize G)) ↔
      ∃ A, Atom G k A ∧ cutList A G.vertices = r := by
  intro r
  rw [(uniq _).2,List.mem_map]
  constructor
  · rintro ⟨xs,h,rfl⟩
    obtain ⟨m,test⟩ := List.mem_filter.mp h
    refine ⟨asSet xs,⟨(stable_iff cspec).mp (piece_sound m),?_⟩,(norm _ _).symm⟩
    intro B safe le
    obtain ⟨ys,my,sub⟩ := piece_cover s ((stable_iff cspec).mpr safe)
    exact fun z bz => of_decide_eq_true test ys my (le.chain sub) z (sub z bz)
  · rintro ⟨A,⟨safe,maxA⟩,rfl⟩
    obtain ⟨xs,m,sub⟩ := piece_cover s ((stable_iff cspec).mpr safe)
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
  · simpa only [solve,Release.atom_iff] using maximal_spec s eq

end CliqueCoverage.Engine
