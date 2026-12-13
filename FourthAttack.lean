import Shogi.Formations.Recaptures

/-!
Verify the attack table for four successive checks on c. Replace
each defending non-king by a promoted pawn for occupancy. On defense
allow each one the union of dragon and horse movement toward c, with
no hand or stock restrictions on those extra powers.
-/

namespace Shogi.FourthAttack
open Formations

abbrev Layout := List (Square × Piece)

def goldStep : Piece := ⟨.sente,.pawn,true⟩
def lance : Piece := ⟨.sente,.lance,false⟩
def knight : Piece := ⟨.sente,.knight,false⟩
def silver : Piece := ⟨.sente,.silver,false⟩
def rook : Piece := ⟨.sente,.rook,false⟩
def bishop : Piece := ⟨.sente,.bishop,false⟩

def placeholder : Piece := ⟨.gote,.pawn,true⟩
def dragon : Piece := ⟨.gote,.rook,true⟩
def horse : Piece := ⟨.gote,.bishop,true⟩

def dominance : Bool := squares.all fun x =>
  ([Kind.king,.rook,.bishop,.gold,.silver,.knight,.lance,.pawn]).all fun k =>
    [false,true].all fun promoted => [false,true].all fun path =>
      !attacksWith path ⟨.gote,k,promoted⟩ x 10 ||
        attacksWith path dragon x 10 || attacksWith path horse x 10

set_option maxHeartbeats 5000000 in
theorem all_recaptures_covered : dominance = true := by decide +kernel

structure Plan where
  wave : Layout
  reserve : Layout
  deriving Repr

def filterFree (occupied : List Square) (men : Layout) :=
  men.filter fun (x,_) => !occupied.contains x

/-- All ranks are counted from Gote. The extra z lies outside a,b,c,d. -/
def twoKnights (z : Square) (u pin : Piece) : Plan :=
  let order := [(18,goldStep),(27,knight),(2,u),(20,goldStep),(11,goldStep),(29,knight)]
  ⟨filterFree [z] order, if z == 27 || z == 36 then [] else [(36,pin)]⟩

def direct : Layout := [(18,goldStep),(2,silver),(20,goldStep),(11,goldStep)]

def fewKnights (z : Square) (one : Bool) : Plan :=
  let extra := if one then (if z == 29 then 27 else 29,knight)
    else if z == 11 || z == 12 then (30,bishop) else (12,rook)
  let wave := filterFree [z] direct ++ [extra]
  let pin := if z == 27 || (one && z == 29) then [] else [(27,lance)]
  ⟨wave,if wave.length == 4 then (28,lance) :: pin else pin⟩

def noFixedD (z y : Square) : Plan := Id.run do
  let taken := [z,y]
  let mut wave := filterFree taken direct ++ [(19,lance)]
  if wave.length < 5 && !taken.contains 28 then wave := wave ++ [(28,lance)]
  if wave.length < 5 then
    let next := if !taken.contains 11 && !taken.contains 12 then (12,rook)
      else if !taken.contains 20 && !taken.contains 30 then (30,bishop) else (37,rook)
    wave := wave ++ [next]
  return ⟨wave,if taken.contains 27 then [] else [(27,lance)]⟩

def neighboring (x y : Square) : Bool :=
  attacksWith true ⟨.gote,.king,false⟩ x y

def position (fixed : List Square) (plan : Plan) : Option Position := do
  let some remote := squares.find? fun x => rank x ≥ 6 && fixed.all fun y =>
    x != y && !neighboring x y && !attacksWith true ⟨.gote,.knight,false⟩ y x
    | failure
  let guards := fixed.map (fun x => (x,placeholder))
  -- The analytical construction surrounds the distant king. Leaving
  -- those blockers out here only adds possible long recaptures on c.
  let men := [(0,⟨.gote,.king,false⟩),(remote,⟨.sente,.king,false⟩)] ++
    guards ++ plan.wave ++ plan.reserve
  let mut board : Board := Vector.replicate 81 none
  for (x,p) in men do
    if (board.get x).isSome || (!p.promoted && deadRank p.side p.kind x) then failure
    board := board.set x.val (some p) x.isLt
  if checked board .sente || checked board .gote then failure
  return ⟨.sente,board,Vector.replicate 14 0⟩

/-- Each recapture frees one new square. Future checks take the unit
    now on c, so the previous capturer's role has no further effect. -/
def audit (p : Position) (remaining : List Square) (order : Layout) : Option Nat := do
  match order with
  | [] => failure
  | (s,r) :: next =>
    unless p.board.get s == some r do failure
    let q ← play? p (.slide s 10 (!r.promoted))
    let checker ← q.board.get 10
    unless attacks q.board checker 10 0 && checked q.board .gote do failure
    if ([1,9,10] : List Square).any fun x => (slide? q 0 x false).isSome then failure
    let mut branches := 0
    for x in remaining do
      unless q.board.get x == some placeholder do failure
      if !attacks q.board dragon x 10 && !attacks q.board horse x 10 then continue
      let board := (q.board.set x.val none x.isLt).set 10 (some placeholder)
      if checked board .gote then continue
      let count ← audit ⟨.sente,board,q.hands⟩ (remaining.erase x) next
      branches := branches + count
    return max 1 branches
termination_by order.length

def run (x y : Square) (plan : Plan) : Option Nat := do
  let p ← position [1,9,10,x,y] plan
  audit p [1,9,x,y] (plan.wave.take 4)

def test (x y : Square) (plan : Plan) : IO Nat := do
  let some branches := run x y plan
    | throw (IO.userError s!"Incomplete attack on layout {x}, {y} using {repr plan}.")
  return branches

def verify : IO Unit := do
  let extras := squares.filter fun x => !([0,1,9,10,19] : List Square).contains x
  let mut occupied := 0
  let mut openSite := 0
  for z in extras do
    for (u,pin) in [(silver,lance),(silver,rook),(bishop,lance)] do
      occupied := occupied + (← test 19 z (twoKnights z u pin))
    for one in [false,true] do
      occupied := occupied + (← test 19 z (fewKnights z one))
    for y in extras do
      if y ≤ z then continue
      openSite := openSite + (← test z y (noFixedD z y))
  unless extras.length == 76 && occupied == 1155 && openSite == 3463 do
    throw (IO.userError s!"Unexpected terminal counts {occupied}, {openSite}.")
  IO.println s!"Fixed d   380 source plans   {occupied} terminal branches"
  IO.println s!"Free d   2850 source plans   {openSite} terminal branches"

end Shogi.FourthAttack

#print axioms Shogi.FourthAttack.all_recaptures_covered

def main : IO Unit := Shogi.FourthAttack.verify
