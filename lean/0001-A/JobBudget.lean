import Traversal
import SearchCost

/- Charge actual children of a call. No agreement with a particular
   noncomputable root tie-break is assumed. -/
namespace CliqueCoverage.Engine.Cost
set_option autoImplicit false
variable {N : Nat} {G : Graph (Fin N)} [DecidableRel G.edge]
  {law : LevelLaw N} {k : Nat} {p u v : Job G}

def Split (k : Nat) (p u : Job G) :=
  ∃ i, Branch G k p.state (dist k p) u.state i

def Prepared (u : Job G) :=
  letI := u.active
  u.net.rows = (@selectRows _ G u.state.R u.active u.table).rows

theorem spawned (m : u ∈ spawn law k p) :
    Split k p u ∧ u.table = p.table ∧ Prepared u := by
  unfold spawn at m
  obtain ⟨x,_,eq⟩ := List.mem_filterMap.mp m
  split at eq
  · rename_i rx
    split at eq
    · rename_i test
      cases eq
      unfold leaderTest at test
      letI := p.active
      let tab := Desc.build (pack p).view ((pack p).levels k).get ((law (pack p) p.valid k).imp fun _ h => h.2)
      letI := tab.lookup (((pack p).levels k).get x) x
      have pos := (of_decide_eq_true test).1
      exact ⟨⟨dist k p x,⟨x,⟨rx,Nat.le_refl _⟩,rfl⟩,pos⟩,rfl,rfl⟩
    · contradiction
  · contradiction

theorem siblings (law : LevelLaw N) (k : Nat) (p : Job G) :
    (spawn law k p).Pairwise (fun u v => u.state ≠ v.state) := by
  let d := dist k p
  letI := p.active
  have bfs : ∃ r, BFS G p.state r d := (law (pack p) p.valid k).imp fun _ h => h.2
  let tab := Desc.build (pack p).view d bfs
  have least (x : Fin N) (test : leaderTest G p d tab x = true) :
      ∀ y, zone G p.state d (d x) x y → d y = d x → x.val ≤ y.val := by
    unfold leaderTest at test
    letI := tab.lookup (d x) x
    exact (of_decide_eq_true test).2
  unfold spawn
  apply List.pairwise_filterMap.mpr
  apply List.Pairwise.imp _ G.nodup
  intro x y ne a ha b hb
  split at ha <;> try contradiction
  rename_i rx
  split at ha <;> try contradiction
  rename_i tx
  split at hb <;> try contradiction
  rename_i ry
  split at hb <;> try contradiction
  rename_i ty
  cases ha
  cases hb
  intro eq
  change child G k p.state d (d x) x = child G k p.state d (d y) y at eq
  have xy : zone G p.state d (d x) x y := by
    change (child G k p.state d (d x) x).R y
    rw [eq]; exact ⟨⟨ry,Nat.le_refl _⟩,.start⟩
  have yx : zone G p.state d (d y) y x := by
    change (child G k p.state d (d y) y).R x
    rw [← eq]; exact ⟨⟨rx,Nat.le_refl _⟩,.start⟩
  have de := Nat.le_antisymm (component_sub _ xy).2 (component_sub _ yx).2
  exact ne (Fin.ext (Nat.le_antisymm (least x tx y xy de.symm) (least y ty x yx de)))

omit [DecidableRel G.edge] in
theorem width (p : Job G) : (pack p).q ≤ N := by
  let b := (pack p).view
  have le := packing (List.finRange N) (fun i x => b.rep i = x)
    (List.nodup_finRange (pack p).q) (fun i _ => ⟨_,List.mem_finRange _,rfl⟩)
    (fun i j _ ne h e => ne ((b.sectionID i).symm.trans
      ((congrArg b.id (h.trans e.symm)).trans (b.sectionID j))))
  simpa using le

omit [DecidableRel G.edge] in
theorem positive (p : Job G) : 0 < (pack p).q :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (pack p).seed.isLt

variable [Nonempty (Fin N)]

noncomputable def base (k : Nat) (p u : Job G) := floorV G (dist k p) u.state.R
def spare (p : Job G) (r : Fin N) :=
  (List.finRange (pack p).q).erase ((pack p).view.id r)

omit [DecidableRel G.edge] [Nonempty (Fin N)] in
theorem spare_length (p : Job G) (r : Fin N) : (spare p r).length = extra p := by
  rw [spare,List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]; rfl

omit [DecidableRel G.edge] [Nonempty (Fin N)] in
theorem spare_mem {x r : Fin N} (rx : p.state.R x) (rr : p.state.R r)
    (ne : ¬ p.state.same x r) : (pack p).view.id x ∈ spare p r :=
  (List.mem_erase_of_ne (fun e => ne (((pack p).view.same x r rx rr).mpr e))).mpr
    (List.mem_finRange _)

theorem children_le (law : LevelLaw N) (k : Nat) (p : Job G) :
    (spawn law k p).length ≤ extra p := by
  obtain ⟨r,pick,bfs⟩ := law (pack p) p.valid k
  rw [← spare_length p r]
  let b := (pack p).view
  let pay (u : Job G) (z : Fin (pack p).q) := Split k p u ∧ b.id (base k p u) = z
  apply packing _ pay (siblings law k p)
  · intro u m
    obtain ⟨i,h⟩ := (spawned m).1
    obtain ⟨mem,eq⟩ := h.base bfs
    have rx := (h.highAt mem).1
    exact ⟨_,spare_mem rx pick.1 (fun a => Nat.ne_of_gt h.pos
      (eq.symm.trans ((bfs.zero _ rx).mpr a))),⟨i,h⟩,rfl⟩
  · rintro u v z ne ⟨⟨i,h⟩,eq⟩ ⟨⟨j,g⟩,eq'⟩
    obtain ⟨mx,dx⟩ := h.base bfs
    obtain ⟨my,dy⟩ := g.base bfs
    have rx := (h.highAt mx).1
    have ry := (g.highAt my).1
    have same := (b.same _ _ rx ry).mpr (eq.trans eq'.symm)
    have ij := dx.symm.trans ((bfs.constant _ _ rx ry same).trans dy)
    clear dy
    subst j
    exact ne ((h.from_seed (h.rebase bfs mx ry same)).trans (g.from_seed my).symm)

abbrev Token (G : Graph (Fin N)) := Job G × Fin N

noncomputable def tokens (k : Nat) (p u : Job G) : List (Token G) :=
  (spare u (base k p u)).map fun idx => (u,(pack u).view.rep idx)

def apart (a b : Token G) := a.1.state = b.1.state → ¬ a.1.state.same a.2 b.2

omit [DecidableRel G.edge] in
theorem token_sep (p u : Job G) (k : Nat) : (tokens k p u).Pairwise apart := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ ((List.nodup_finRange _).erase _)
  intro i j ne _ same
  let b := (pack u).view
  exact ne ((b.sectionID i).symm.trans
    (((b.same _ _ (b.inside i) (b.inside j)).mp same).trans (b.sectionID j)))

theorem children_extra (law : LevelLaw N) (k : Nat) (p : Job G) :
    ((spawn law k p).map extra).sum ≤ extra p := by
  let kids := spawn law k p
  have sep : (kids.flatMap (tokens k p)).Pairwise apart := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun u _ => token_sep p u k,?_⟩
    apply List.Pairwise.imp _ (siblings law k p)
    intro u v ne a ma b mb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ma
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mb
    exact fun eq => False.elim (ne eq)
  obtain ⟨r,pick,bfs⟩ := law (pack p) p.valid k
  let b := (pack p).view
  let pay (a : Token G) (w : Fin (pack p).q) := ∃ i z,
    Branch G k p.state (dist k p) a.1.state i ∧ a.1.state.R a.2 ∧
    Raw G p.state (dist k p) a.1.state i a.2 z ∧ b.id z = w
  have funded (a : Token G) (m : a ∈ kids.flatMap (tokens k p)) :
      ∃ w ∈ spare p r, pay a w := by
    obtain ⟨u,mem,ma⟩ := List.mem_flatMap.mp m
    obtain ⟨idx,mi,rfl⟩ := List.mem_map.mp ma
    obtain ⟨i,h⟩ := (spawned mem).1
    let c := (pack u).view
    have other : ¬ u.state.same (c.rep idx) (base k p u) := by
      intro same
      have e := (c.sectionID idx).symm.trans
        ((c.same _ _ (c.inside idx) (h.base bfs).1).mp same)
      exact (List.nodup_finRange _).not_mem_erase (show c.id (base k p u) ∈
        spare u (base k p u) from e ▸ mi)
    obtain ⟨z,bill⟩ := raw_exists h (c.inside idx) other
    obtain ⟨_,_,rz,ne⟩ := raw_info h bfs (c.inside idx) bill
    exact ⟨_,spare_mem rz pick.1 ne,i,z,h,c.inside idx,bill,rfl⟩
  have le : (kids.flatMap (tokens k p)).length ≤ (spare p r).length := by
    apply packing _ pay sep funded
    rintro a c w diff ⟨i,x,h,ax,bill,e⟩ ⟨j,y,g,cy,bill',e'⟩
    have rx := (raw_info h bfs ax bill).2.2.1
    have ry := (raw_info g bfs cy bill').2.2.1
    have same := (b.same _ _ rx ry).mpr (e.trans e'.symm)
    obtain ⟨eq,xy⟩ := raw_injective p.valid bfs h g ax cy bill bill' same
    exact diff eq xy
  simpa only [List.length_flatMap,tokens,List.length_map,spare_length,kids] using le

end CliqueCoverage.Engine.Cost
