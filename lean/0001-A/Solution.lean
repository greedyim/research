import ExtendedCost
import Canonical

namespace CliqueCoverage.Release
open DAG
variable {V : Type} {G : Graph V} {S : PredV V} {x y : V} {k : Nat}

theorem cut_iff : Paper.Cut G.edge S x y ↔ ¬ S x ∧ ¬ S y ∧ ¬ side G S x y := by
  constructor
  · rintro ⟨nx,ny,A,ax,ay,closed⟩
    exact ⟨nx,ny,fun path => ay (side_connected G S x A ⟨x,⟨nx,.start⟩,ax⟩
      (fun u v su au sv e => closed u v au (component_sub u su) (component_sub v sv) e)
      y path)⟩
  · rintro ⟨nx,ny,cut⟩
    exact ⟨nx,ny,side G S x,⟨nx,.start⟩,cut,fun _ _ au _ nv e => component_extend au nv e⟩

theorem small_iff : Small G k S ↔ Paper.Bounded G.vertices G.edge k S := by
  unfold Small size tally Paper.Bounded
  rw [List.countP_eq_length_filter]
  rfl

theorem target_iff (conn : Connected G.edge (AllV V)) :
    Target G k S ↔ Paper.Target G.vertices G.edge k S := by
  constructor
  · rintro ⟨sm,x,y,p⟩
    exact ⟨small_iff.mp sm,nonempty_cut conn p,x,y,cut_iff.mpr ⟨p.left,p.right,p.cut⟩,
      fun T le lt cut => (cut_iff.mp cut).2.2 (p.minimal T le lt)⟩
  · rintro ⟨sm,_,x,y,c,h⟩
    obtain ⟨nx,ny,n⟩ := cut_iff.mp c
    refine ⟨small_iff.mpr sm,x,y,nx,ny,n,?_⟩
    intro T le lt
    exact Classical.byContradiction fun t => h T le lt (cut_iff.mpr
      ⟨fun a => nx (le x a),fun a => ny (le y a),t⟩)

theorem safe_iff : Safe G k S ↔ Paper.Inseparable G.vertices G.edge k S := by
  constructor
  · intro h x y ax ay T sm c
    obtain ⟨nx,ny,cut⟩ := cut_iff.mp c
    exact cut (h x y ax ay T (small_iff.mpr sm) nx ny)
  · intro h x y ax ay T sm nx ny
    exact Classical.byContradiction fun cut =>
      h x y ax ay T (small_iff.mp sm) (cut_iff.mpr ⟨nx,ny,cut⟩)

theorem atom_iff : Atom G k S ↔ Paper.Atom G.vertices G.edge k S := by
  unfold Atom Paper.Atom
  simp only [safe_iff, Sub]

theorem certified (G : Graph V) (conn : Connected G.edge (AllV V))
    (k : Nat) (hk : 1 ≤ k) (start : V) (E : Paper.Edges G.edge) :
    letI : Nonempty V := ⟨start⟩
    Nonempty (Levels G k start E.rows) ∧
    ∀ L : Levels G k start E.rows,
      let ordered := (savedCuts L).map (encode G)
      let rows := uniqueCuts G.vertices.length k ordered
      rows.Nodup ∧
      (∀ row, row ∈ rows ↔ ∃ S, Paper.Target G.vertices G.edge k S ∧ encode G S = row) ∧
      (∀ row, row ∈ rows → row.Pairwise (· < ·)) ∧
      (savedBags L).Nodup ∧ (∀ A, A ∈ savedBags L ↔ Paper.Atom G.vertices G.edge k A) ∧
      extended L ≤ 8*(k*E.rows.length) + 56*(k*k*G.vertices.length) ∧
      ∀ raw, Paper.Reordered raw ordered →
        (raw.map fun r => (Paper.orderIDs r).1) = ordered ∧
        2 * Paper.comparisons raw ≤ k*(k-1)*(G.vertices.length - 1) := by
  letI : Nonempty V := ⟨start⟩
  refine ⟨⟨fun n => Classical.choice (layer_exists conn k start n E.rows)⟩,?_⟩
  intro L
  obtain ⟨nd,mem,lt,uniq,atoms,cost⟩ := checked_reduction conn hk L
  refine ⟨nd,?_,lt,uniq,fun A => (atoms A).trans atom_iff,cost,?_⟩
  · intro row
    rw [mem]
    simp only [target_iff conn]
  · intro raw perm
    have bound : (savedCuts L).length ≤ G.vertices.length - 1 := by
      rw [savedCuts_eq conn L]
      exact survivor_bound conn (log_catalog L) _
    obtain ⟨eq,c⟩ := Paper.batch k _ _ perm (by
      intro r mr
      obtain ⟨T,m,rfl⟩ := List.mem_map.mp mr
      refine ⟨encode_ordered G T,?_⟩
      rw [savedCuts_eq conn L] at m
      rw [encode,List.length_map,cutList,← List.countP_eq_length_filter]
      exact ((survivors_spec conn (first_policy conn L) (log_catalog L) T).mp m).1.2)
    rw [List.length_map] at c
    exact ⟨eq,Nat.le_trans c (Nat.mul_le_mul_left _ bound)⟩

end CliqueCoverage.Release
#print axioms CliqueCoverage.Release.certified
