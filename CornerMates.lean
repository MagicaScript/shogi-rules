import Shogi.Board

/-!
Verify the attacks against all five-piece specifications that can pass
the initial vacancy tests. Coordinates use the row-major square indices
of Shogi.Board. The defender is Gote.
-/

namespace Shogi.CornerMates

abbrev Layout := List (Square × Piece)

def roles : List Piece := droppable.flatMap fun k =>
  if k.canPromote then [⟨.gote,k,false⟩,⟨.gote,k,true⟩] else [⟨.gote,k,false⟩]

def knights := roles.filter (fun p => p.kind == .knight)

def stock : Kind → Nat
  | .king | .rook | .bishop => 2
  | .pawn => 18
  | _ => 4

def used (men : Layout) (k : Kind) := men.countP (fun (_,p) => p.kind == k)

/-- Only the three men on file 1 can duplicate a defending pawn. -/
def admissible (fixed : Layout) : Bool :=
  used fixed .bishop ≤ 2 && used fixed .rook ≤ 2 &&
  fixed.countP (fun (s,p) => column s == 1 && p == ⟨.gote,.pawn,false⟩) ≤ 1 &&
  fixed.all (fun (s,p) => p.promoted || !deadRank .gote p.kind s)

def position (men : Layout) : Option Position := do
  let mut board : Board := Vector.replicate 81 none
  for (s,p) in men do
    if (board.get s).isSome || (!p.promoted && deadRank p.side p.kind s) then failure
    board := board.set s.val (some p) s.isLt
  let mut hands : Hands := Vector.replicate 14 0
  for k in droppable do
    let n := used men k
    if n > stock k then failure
    hands := setCount hands .sente k (stock k - n)
  if checked board .sente || checked board .gote then failure
  return ⟨.sente,board,hands⟩

def goldStep : Piece := ⟨.sente,.pawn,true⟩
def rook : Piece := ⟨.sente,.rook,false⟩
def bishop : Piece := ⟨.sente,.bishop,false⟩
def knight : Piece := ⟨.sente,.knight,false⟩
def lance : Piece := ⟨.sente,.lance,false⟩

structure Attack where
  men : Layout
  first : Square × Square
  second : Option (Square × Square) := none

def plan (fixed : Layout) (z : Square) (c extra : Piece) : Attack :=
  if z != 19 then
    if z == 2 then
      ⟨[(19,goldStep),(18,goldStep),(27,lance),(20,bishop),(11,goldStep)],
       (19,9),some (18,9)⟩
    else if z == 20 then
      ⟨[(2,rook),(11,goldStep),(19,goldStep),(18,lance)],(11,10),none⟩
    else
      ⟨[(2,goldStep),(20,bishop),if z == 11 then (3,rook) else (11,goldStep)],
       (2,1),none⟩
  else if used fixed .bishop < 2 then
    let pin : Layout := if used fixed .lance < 4 then [(18,lance)] else []
    ⟨[(2,goldStep),(11,goldStep),(20,bishop)] ++ pin,(2,1),none⟩
  else if extra.kind != .rook then
    ⟨[(2,goldStep),(11,goldStep),(20,knight),(18,lance)],(2,1),some (11,1)⟩
  else if c.kind != .rook then
    ⟨[(2,goldStep),(11,goldStep),(38,knight),(18,lance)],(38,19),some (2,1)⟩
  else
    ⟨[(11,goldStep),(36,knight),(38,knight),(18,lance)],(38,19),some (36,19)⟩

/-- An adjacent or knight check leaves only king moves and captures
    of the checker. Include both choices of promotion for every retake. -/
def evasions (p : Position) (move : Square × Square) : Option (List Position) := do
  let (src,dst) := move
  let q ← slide? p src dst false
  let checker ← q.board.get dst
  unless attacks q.board checker dst 0 &&
      ([1,9,10].contains dst || (dst == 19 && checker == knight)) do
    failure
  let mut replies := []
  for t in ([1,9,10] : List Square) do
    if let some r := slide? q 0 t false then replies := r :: replies
  for s in squares do
    if s == 0 then continue
    if let some unit := q.board.get s then
      if unit.side != .gote then continue
      for promote in [false,true] do
        if let some r := slide? q s dst promote then replies := r :: replies
  return replies

def trial (fixed : Layout) (z : Square) (c extra : Piece) : Option Nat := do
  let attack := plan fixed z c extra
  let remote : Square := if column z ≥ 6 && 3 ≤ rank z && rank z ≤ 7 then 8 else 53
  let p ← position ((remote,⟨.sente,.king,false⟩) :: (attack.men ++ fixed))
  let replies ← evasions p attack.first
  match replies with
  | [] => return 1
  | [r] =>
    let next ← attack.second
    let escapes ← evasions r next
    if escapes.isEmpty then return 3 else failure
  | _ => failure

def audit (source : Bool) : IO Unit := do
  let mut one := 0
  let mut three := 0
  let pieces := if source then roles else knights
  let extras : List Square := if source then [19] else
    squares.filter (fun s => !([0,1,9,10,19] : List Square).contains s)
  for z in extras do
    for a in pieces do
      for b in pieces do
        for c in pieces do
          for extra in pieces do
            let fixed : Layout := [(0,⟨.gote,.king,false⟩),(1,a),(9,b),(10,c),(z,extra)]
            if !admissible fixed then continue
            match trial fixed z c extra with
            | some 1 => one := one+1
            | some 3 => three := three+1
            | _ => throw (IO.userError s!"Unresolved defense {repr fixed}")
  let expected := if source then 27344 else 1072
  unless one + three == expected do
    throw (IO.userError s!"Expected {expected} five-piece specifications, found {one+three}.")
  let label := if source then "Knight source fixed" else "Four knights elsewhere"
  IO.println s!"{label}   Mate in one {one}   Mate in three {three}   Total {one+three}"

end Shogi.CornerMates

def main : IO Unit := do
  Shogi.CornerMates.audit false
  Shogi.CornerMates.audit true
