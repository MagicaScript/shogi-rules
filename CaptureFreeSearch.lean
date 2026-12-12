import Shogi.Enumeration
import Std.Data.TreeMap

/-!
Exhaust the defending formations for a capture-free setup in at most
five turns. Orient the defender as Gote. Erasing the opponent permits
extra slides and exposes every friend to fewer checks, so the search
includes every friendly layout from a legal capture-free game.
-/

namespace QuietSetup
open Shogi

structure Layout where
  board : Board
  king : Square

def first : Layout where
  board := Vector.ofFn fun x =>
    (initial.board.get x).filter fun p => p.side == .gote
  king := 4

def close (a b : Square) (moves : Nat) : Bool :=
  rank a ≤ rank b + moves && rank b ≤ rank a + moves &&
    column a ≤ column b + moves && column b ≤ column a + moves

def required (king : Square) : List Square :=
  squares.filter fun x => close x king 1 ||
    (rank x == rank king + 2 &&
      (column x == column king + 1 || column king == column x + 1))

def goals := squares.map fun k => (k, required k)

def code (p : Piece) : Nat :=
  let k := match p.kind with
    | .king => 0 | .rook => 1 | .bishop => 2 | .gold => 3
    | .silver => 4 | .knight => 5 | .lance => 6 | .pawn => 7
  k * 2 + p.promoted.toNat

/-- All pieces here belong to Gote. Each code stores the square, kind
    and promotion bit. Equal keys therefore specify equal layouts. -/
def key (b : Board) : List Nat :=
  squares.filterMap fun x => (b.get x).map fun p => x.val * 16 + code p

abbrev Layer := Std.TreeMap (List Nat) Layout

/-- A target list on an unobstructed board. Actual rays are checked again
    on the occupied board when generating a transition. -/
def destinations : Array (List Square) := Id.run do
  let mut output := Array.replicate (81 * 16) []
  for k in Kind.king :: droppable do
    for up in [false,true] do
      let p : Piece := ⟨.gote,k,up⟩
      for x in squares do
        let empty : Board := Vector.replicate 81 none
        output := output.set! (x.val * 16 + code p) (squares.filter (attacks empty p x))
  return output

def generate (current : Layout) (left : Nat) (out : Layer) : Layer := Id.run do
  let possible := goals.filterMap fun (k,needed) =>
    if close current.king k left then
      let missing := needed.countP fun x => (current.board.get x).isNone
      if missing ≤ left then some (k,needed,missing) else none
    else none
  let mut next := out
  for src in squares do
    let some p := current.board.get src | continue
    for dst in destinations[src.val * 16 + code p]! do
      if (current.board.get dst).isSome then continue
      let king := if p.kind == .king then dst else current.king
      -- Vacating a required square adds a hole. Filling one removes a hole.
      if !possible.any (fun (k,needed,missing) =>
        close king k (left - 1) &&
        missing + (needed.contains src).toNat < left + (needed.contains dst).toNat) then
        continue
      if !attacks current.board p src dst then continue
      for up in [false,true] do
        if up then
          if p.promoted || !p.kind.canPromote || !(inCamp .gote src || inCamp .gote dst) then continue
        else if !p.promoted && deadRank .gote p.kind dst then continue
        let piece := {p with promoted := p.promoted || up}
        let board := (current.board.set src.val none src.isLt).set dst.val (some piece) dst.isLt
        next := next.insert (key board) ⟨board,king⟩
  return next

def layouts (turns : Nat) : Layer := Id.run do
  let mut states : Layer := (∅ : Layer).insert (key first.board) first
  for done in [:turns] do
    let mut next : Layer := ∅
    for (_,current) in states do
      next := generate current (turns - done) next
    states := next
  return states

structure Attack where
  src : Square
  guard : Square
  dst : Square
  jump : Bool
  knightGuard : Bool

def attacksToTry : List Attack := [
  ⟨2,11,3,false,false⟩, ⟨6,15,5,false,false⟩,
  ⟨33,35,16,true,true⟩, ⟨33,17,16,true,false⟩, ⟨35,17,16,true,false⟩,
  ⟨29,27,10,true,true⟩, ⟨29,9,10,true,false⟩, ⟨27,9,10,true,false⟩]

def man (knight : Bool) : Piece :=
  if knight then ⟨.sente,.knight,false⟩ else ⟨.sente,.pawn,true⟩

def remaining (a : Attack) : Hands :=
  let knights := a.jump.toNat + a.knightGuard.toNat
  let counts : List (Kind × Nat) := [(.rook,1),(.bishop,1),(.gold,2),(.silver,2),
    (.knight,2-knights),(.lance,2),(.pawn,7+knights)]
  counts.foldl (fun h (k,n) => setCount h .sente k n) (Vector.replicate 14 0)

/-- The attacker's king is at 2i. Only the two displayed attacking pieces
    are on the board besides that king. All remaining attackers are in hand. -/
def mate (b : Board) (a : Attack) : Bool := Id.run do
  let extra : List (Square × Piece) :=
    [(79,⟨.sente,.king,false⟩),(a.src,man a.jump),(a.guard,man a.knightGuard)]
  if !(decide (extra.map Prod.fst).Nodup) || extra.any (fun (x,_) => (b.get x).isSome) then
    return false
  let board := extra.foldl (fun pos (x,p) => pos.set x.val (some p) x.isLt) b
  if checked board .gote || checked board .sente then return false
  let pos : Position := ⟨.sente,board,remaining a⟩
  let some after := play? pos (.slide a.src a.dst a.jump) | return false
  return checked after.board .gote && (continuations after).isEmpty

def run (turns : Nat) (expected : List (Square × Nat)) : IO Unit := do
  let states := layouts turns
  let mut count : Nat := 0
  for (_,state) in states do
    unless kingSquare state.board .gote == some state.king do
      throw (IO.userError "The tracked king differs from the board.")
    unless (required state.king).all (fun x => (state.board.get x).isSome) do
      throw (IO.userError "A layout does not cover all required squares.")
    unless attacksToTry.any (mate state.board) do
      throw (IO.userError s!"No mating completion for {key state.board}")
    count := count + 1
  let mut total := 0
  for (king,n) in expected do
    let actual := states.toList.countP fun (_,state) => state.king == king
    unless actual == n do
      throw (IO.userError s!"Expected {n} layouts at square {king.val}, found {actual}.")
    total := total + n
  unless count == total do throw (IO.userError "Unexpected king location.")
  IO.println s!"Turns {turns}   Layouts {states.size}   Confirmed mates {count}"

end QuietSetup

def main : IO Unit := do
  QuietSetup.run 3 [(4,1)]
  QuietSetup.run 4 [(4,11),(6,1)]
  QuietSetup.run 5 [(2,1),(4,89),(6,18)]
