import Shogi.Formations.Corner.Checks

/-!
Test the set of checking triples in ThreeChecks.md. The first two
defending moves follow the published strategy exactly. The third can
be any legal board capture of the checker, including a king move.
-/

namespace Shogi.CheckingWords
open Corner Corner.Three

abbrev Layout := List (Square × Piece)
abbrev Word := Square × Square × Square

def setups : List (List Square × List Square) :=
  [([2,18,20],[28,29,38]), ([2,18],[20,36,38]), ([2],[18,20,38])]

def position (pawns knights : List Square) : Option Position := do
  let men : Layout :=
    [(0,king),(1,horse),(9,knight),(10,dragon),(19,horse),(11,dragon),
     (53,⟨.sente,.king,false⟩),(45,⟨.sente,.lance,false⟩),(37,⟨.sente,.lance,false⟩)] ++
    pawns.map (fun x => (x,⟨.sente,.pawn,true⟩)) ++
    knights.map (fun x => (x,⟨.sente,.knight,false⟩))
  let mut board : Board := Vector.replicate 81 none
  for (x,r) in men do
    if (board.get x).isSome || (!r.promoted && deadRank r.side r.kind x) then failure
    board := board.set x.val (some r) x.isLt
  let mut hands : Hands := Vector.replicate 14 0
  for (k,n) in ([(.rook,2),(.bishop,2),(.gold,4),(.silver,4),(.knight,4),(.lance,4),(.pawn,18)] :
      List (Kind × Nat)) do
    let used := men.countP fun (_,r) => r.kind == k
    if used > n then failure
    hands := setCount hands .sente k (n-used)
  if checked board .sente || checked board .gote then failure
  return ⟨.sente,board,hands⟩

def checks (p : Position) : List (Square × Position) :=
  contacts.flatMap fun t =>
    let moves := (squares.flatMap fun s => [.slide s t false, .slide s t true]) ++
      droppable.map (fun k => Move.drop k t)
    moves.filterMap fun m => do
      let q ← play? p m
      unless checked q.board .gote do failure
      return (t,q)

def audit (p : Position) : IO (List Word) := do
  let mut words := []
  for (u,q) in checks p do
    let some p₁ := slide? q (firstFrom u) u false
      | throw (IO.userError s!"First reply failed on {u}.")
    for (v,q₁) in checks p₁ do
      let some p₂ := slide? q₁ (secondFrom u v) v false
        | throw (IO.userError s!"Second reply failed on {u}, {v}.")
      for (w,q₂) in checks p₂ do
        unless squares.any (fun s => (slide? q₂ s w false).isSome) do
          throw (IO.userError s!"No last recapture found on {u}, {v}, {w}.")
        words := (u,v,w) :: words
  return words

def expected : List Word := contacts.flatMap fun u =>
  contacts.flatMap fun v =>
    contacts.filterMap fun w => if (u,v,w) == (19,19,19) then none else some (u,v,w)

def verify : IO Unit := do
  let mut seen := []
  for (pawns,knights) in setups do
    let some p := position pawns knights | throw (IO.userError "Invalid completion.")
    let words ← audit p
    let distinct := words.eraseDups
    IO.println s!"Direct checking lines {words.length}   Distinct triples {distinct.length}"
    seen := (distinct ++ seen).eraseDups
  unless seen.length == 63 && expected.all seen.contains do
    throw (IO.userError "The expected 63 checking triples were not reproduced.")
  IO.println s!"Distinct triples across the three completions {seen.length}"

end Shogi.CheckingWords

def main : IO Unit := Shogi.CheckingWords.verify
