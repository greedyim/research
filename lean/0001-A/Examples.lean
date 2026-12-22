import SearchCost
import Traversal
import Readout

open CliqueCoverage CliqueCoverage.Engine

namespace Example
def path (n : Nat) : Graph (Fin n) where
  vertices := List.finRange n
  nodup := List.nodup_finRange _
  covers := List.mem_finRange
  edge x y := x.val + 1 = y.val ∨ y.val + 1 = x.val
  symm := Or.symm
  simple := by intro x; simp

instance (n : Nat) : DecidableRel (path n).edge :=
  fun x y => inferInstanceAs (Decidable (x.val+1=y.val ∨ y.val+1=x.val))

theorem connected (n : Nat) : Connected (path n).edge (fun _ => True) := by
  rintro P ⟨x,_,px⟩ step y _
  have pos := x.isLt
  have down (i : Nat) : ∀ z : Fin n, z.val = i → P z → P ⟨0,by omega⟩ := by
    induction i with
    | zero =>
      intro z eq pz
      rwa [show (⟨0,by omega⟩ : Fin n) = z from Fin.ext eq.symm]
    | succ i ih =>
      intro z eq pz
      exact ih ⟨i,by omega⟩ rfl (step z _ trivial pz trivial (.inr eq.symm))
  have up (i : Nat) : ∀ z : Fin n, z.val = i → P z := by
    induction i with
    | zero =>
      intro z eq
      rw [show z = (⟨0,by omega⟩ : Fin n) from Fin.ext eq]
      exact down _ x rfl px
    | succ i ih =>
      intro z eq
      exact step ⟨i,by omega⟩ z trivial (ih _ rfl) trivial (.inl eq.symm)
  exact up _ y rfl

#guard solve (path 5) (levelLaw 5) 2 (connected 5) 0 ==
  ([[1],[2],[3]], [[0,1],[1,2],[2,3],[3,4]])

-- The first two blocks share a label. Block 2 is outside it. The
-- auxiliary BFS must choose 1, even though 0 wins the size tie.
def testAdj : Adj 3 := #v[[1,1],[0,0,2],[1]]
def testLabels : Labels 2 3 := #v[some [0],some [0],some [1]]
def chosenCall := decideCall 2 testAdj testLabels 0 (Vector.replicate 2 false)
#guard chosenCall.root == 1
#guard chosenCall.wave.dist == #v[some 1,some 0,some 1]
#guard chosenCall.visits == 18
#guard chosenCall.scratch == #v[false,false]
#guard (decideCall 1 testAdj testLabels 0 (Vector.replicate 2 false)).visits == 9
#guard (decideCall 2 testAdj (testLabels.set 2 none) 0 (Vector.replicate 2 false)).root == 2

-- The doubled edge is tested in both directions, but merges only once.
def index := Desc.sweep (fun x : Fin 3 => x) (Desc.arcs testAdj)
#guard index.last.checks == 6
#guard index.last.merges == 2
#guard index.atHeight[2] == #v[0,1,2]
#guard index.atHeight[1][0] != index.atHeight[1][1]
#guard index.atHeight[1][1] == index.atHeight[1][2]
#guard index.atHeight[0][0] == index.atHeight[0][2]

def tree := Stamp.build (fun x : Fin 3 => x) (Desc.arcs testAdj)
#guard tree.checks == 6 && tree.merges == 2
#guard Stamp.root tree.forest 1 0 != Stamp.root tree.forest 1 1
#guard Stamp.root tree.forest 1 1 == Stamp.root tree.forest 1 2
#guard Stamp.root tree.forest 0 0 == Stamp.root tree.forest 0 2
#guard Stamp.root tree.forest 2 1 != Stamp.root tree.forest 2 2

-- At equal weights the first root becomes a child. The chain from 0
-- attains the depth bound, even when all links share one timestamp.
def balanced := Stamp.run 5 [(0,1),(2,3),(4,5),(6,7),(1,3),(5,7),(3,7)] (Stamp.start 8)
#guard Stamp.lookup balanced.forest 5 0 == (7,4)
#guard Stamp.lookup balanced.forest 6 0 == (0,1)
#guard Stamp.steps 8 == 4
#guard (Stamp.build (fun x : Fin 0 => x) []).checks == 0
#guard (Stamp.build (fun x : Fin 1 => x) [(0,0)]).probes == 2

-- Keep both boundary directions whose source is active.
def localRows := selectRows (fun x : Fin 5 => x = 2 ∨ x = 3) (sources (path 5))
#guard localRows.rows == [(2,1),(2,3),(3,2),(3,4)]
#guard (localProject (fun x : Fin 5 => x = 2 ∨ x = 3) id localRows).visits == 4

-- The initial seed is the endpoint. Its children's local lists grow
-- quadratically even though their quotient slots grow only linearly.
open CliqueCoverage.Engine.Cost
def firstLayer (n : Nat) (s : Fin n) :=
  let js := jobs (G := path n) (levelLaw n) 2 (connected n) s 1
  (js.length, sumOn js localSize, sumOn js lengthQ, sumOn js extra, sumOn js misses)

#guard firstLayer 1 0 == (0,0,0,0,0)
#guard firstLayer 5 0 == (4,16,6,3,7)
#guard firstLayer 9 0 == (8,64,14,7,15)
#guard firstLayer 9 4 == (8,32,12,6,14)
#guard (Engine.Cost.calls (G := path 5) (levelLaw 5) 0 (connected 5) 0).isEmpty
#guard (jobs (G := path 5) (levelLaw 5) 8 (connected 5) 0 5).isEmpty
#guard sumOn (Engine.Cost.calls (G := path 5) (levelLaw 5) 2 (connected 5) 0)
    (core (levelLaw 5) 2) ≤ 2 * (10*5 + 8*(3+2*(Nat.log2 5+1)))
end Example
