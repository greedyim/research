import Verified

open CliqueCoverage CliqueCoverage.Engine

namespace Input

def graph (n : Nat) (es : List (Nat × Nat)) : Graph (Fin n) where
  vertices := List.finRange n
  nodup := List.nodup_finRange _
  covers := List.mem_finRange
  edge x y := x ≠ y ∧ ((x.val,y.val) ∈ es ∨ (y.val,x.val) ∈ es)
  symm := fun h => ⟨Ne.symm h.1,h.2.symm⟩
  simple := fun _ h => h.1 rfl

instance (n : Nat) (es : List (Nat × Nat)) : DecidableRel (graph n es).edge :=
  fun _ _ => by unfold graph; dsimp; infer_instance

theorem connected {n : Nat} {g : Graph (Fin n)} {s : Fin n}
    (all : ∀ x, Walk g.edge s x) : Connected g.edge (fun _ => True) := by
  rintro P ⟨x,_,px⟩ step y _
  have back {z} (p : Walk g.edge s z) : P z → P s := by
    induction p with
    | start => exact id
    | step _ e ih => exact fun h => ih (step _ _ trivial h trivial (g.symm e))
  have start := back (all x) px
  have forward {z} (p : Walk g.edge s z) : P z := by
    induction p with
    | start => exact start
    | step _ e ih => exact step _ _ trivial ih trivial e
  exact forward (all y)

theorem reachable {n : Nat} {g : Graph (Fin n)} (net : Network g) {s x : Fin n}
    (eq : (view net []).color s = (view net []).color x) : Walk g.edge s x := by
  have path := (((view net []).path s x (by simp [view]) (by simp [view])).mp eq).2
  clear eq
  induction path with
  | start => exact .start
  | @step u w _ edge ih =>
    rcases edge.2.2 with e|uw|wu
    · exact .step ih e
    · exact (show u = w from uw) ▸ ih
    · exact (show u = w from Eq.symm wu) ▸ ih

def pairs : List Nat → Except String (List (Nat × Nat))
  | [] => .ok []
  | x::y::rest => (pairs rest).map ((x,y) :: ·)
  | [_] => .error "unpaired endpoint"

def run (ns : List Nat) : Except String String := do
  let n::m::k::rest := ns | throw "expected n m k and m endpoint pairs"
  let es ← pairs rest
  if es.length ≠ m then throw "edge count mismatch"
  if es.any (fun (x,y) => x >= n || y >= n || x == y) then throw "invalid edge"
  if pos : 0 < n then
    let g := graph n es
    let s : Fin n := ⟨0,pos⟩
    letI : DecidableRel g.edge := (cacheRel g.edge).read
    let net := network g
    let v := view net []
    if h : ∀ x, v.color s = v.color x then
      let conn := connected (g := g) (s := s) (fun x => reachable net (s := s) (x := x) (h x))
      let (cuts,bags) := solve g (levelLaw n) k conn s
      return toString (cuts.map (List.map Fin.val)) ++ "\n" ++ toString (bags.map (List.map Fin.val))
    else throw "expected one connected component"
  else throw "expected a nonempty graph"

def parse (text : String) : Except String String := do
  let tokens := (text.splitToList Char.isWhitespace).filter (fun s => !s.isEmpty)
  let nums ← tokens.mapM (fun t => match t.toNat? with
    | some n => Except.ok n
    | none => Except.error ("invalid integer " ++ t))
  run nums
end Input

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Input.parse input with
  | .error msg => IO.eprintln msg; return 1
  | .ok rows => IO.println rows; return 0
