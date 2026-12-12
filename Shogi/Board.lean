/-!
Standard shogi without history or adjudication.
Ranks and columns are zero-based from the top left in the usual diagram.
Column zero is file 9. Rank zero is the first rank, on Gote's side.
-/

namespace Shogi

inductive Side where
  | sente | gote
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

def Side.other : Side → Side
  | .sente => .gote
  | .gote => .sente

@[simp] theorem Side.other_other (s : Side) : s.other.other = s := by cases s <;> rfl

inductive Kind where
  | king | rook | bishop | gold | silver | knight | lance | pawn
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

def droppable : List Kind := [.rook, .bishop, .gold, .silver, .knight, .lance, .pawn]

def Kind.canPromote : Kind → Bool
  | .gold | .king => false
  | _ => true

def Kind.points : Kind → Nat
  | .king => 0
  | .rook | .bishop => 5
  | _ => 1

structure Piece where
  side : Side
  kind : Kind
  promoted : Bool := false
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

abbrev Square := Fin 81
abbrev Board := Vector (Option Piece) 81
abbrev Hands := Vector Nat 14

def squares := List.finRange 81

def column (sq : Square) : Nat := sq.val % 9
def rank (sq : Square) : Nat := sq.val / 9

def distanceToFarRank (s : Side) (sq : Square) : Nat :=
  if s == .sente then rank sq else 8 - rank sq

def inCamp (s : Side) (sq : Square) : Bool := distanceToFarRank s sq < 3

def deadRank (s : Side) (kind : Kind) (sq : Square) : Bool :=
  match kind with
  | .pawn | .lance => distanceToFarRank s sq == 0
  | .knight => distanceToFarRank s sq < 2
  | _ => false

structure Position where
  turn : Side
  board : Board
  hands : Hands
  deriving DecidableEq, Repr

-- Structural list equality also reduces efficiently in the Lean kernel.
instance : BEq Position where
  beq a b := a.turn == b.turn && a.hands.toList == b.hands.toList &&
    a.board.toList == b.board.toList

instance : LawfulBEq Position where
  rfl := by
    intro a
    change (a.turn == a.turn && a.hands.toList == a.hands.toList &&
      a.board.toList == a.board.toList) = true
    simp
  eq_of_beq := by
    rintro ⟨s, b, h⟩ ⟨t, c, i⟩ eq
    change (s == t && h.toList == i.toList && b.toList == c.toList) = true at eq
    simp only [Bool.and_eq_true, beq_iff_eq, Vector.toList_inj] at eq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
    rfl

def pocket (s : Side) (k : Kind) : Fin 14 :=
  let slot : Fin 7 := match k with
    | .rook => 0
    | .bishop => 1
    | .gold => 2
    | .silver => 3
    | .knight => 4
    | .lance => 5
    | .pawn => 6
    | .king => 0
  if s == .sente then ⟨slot.val, by omega⟩ else ⟨slot.val + 7, by omega⟩

def countInHand (hands : Hands) (s : Side) (k : Kind) : Nat :=
  if k == .king then 0 else hands.get (pocket s k)

def setCount (hands : Hands) (s : Side) (k : Kind) (n : Nat) : Hands :=
  if k == .king then hands else
    let i := pocket s k
    hands.set i.val n i.isLt

private def firstRank : Vector Kind 9 :=
  #v[.lance, .knight, .silver, .gold, .king, .gold, .silver, .knight, .lance]

def initial : Position where
  turn := .sente
  hands := Vector.replicate 14 0
  board := Vector.ofFn fun sq =>
    let s : Side := if rank sq < 4 then .gote else .sente
    let col := column sq
    let kind : Option Kind := match rank sq with
      | 0 | 8 => some (firstRank.get ⟨col, Nat.mod_lt _ (by decide)⟩)
      | 1 => if col == 1 then some .rook else if col == 7 then some .bishop else none
      | 7 => if col == 1 then some .bishop else if col == 7 then some .rook else none
      | 2 | 6 => some .pawn
      | _ => none
    kind.map fun k => ⟨s, k, false⟩

/-- Called only on a nonzero horizontal, vertical or diagonal segment. -/
private def clear (board : Board) (a b : Square) : Bool :=
  let dx := (column b : Int) - column a
  let dy := (rank b : Int) - rank a
  let step := 9 * dy.sign + dx.sign
  (List.range (max dx.natAbs dy.natAbs - 1)).all fun j =>
    let idx := ((a.val : Int) + step * ((j : Int) + 1)).toNat
    (board.getD idx none).isNone

/-- Attack geometry counts pinned pieces. Friendly occupancy of the destination
    is excluded separately for moves. -/
def attacks (board : Board) (p : Piece) (a b : Square) : Bool :=
  if a == b then false else
    let dx := ((column b : Int) - column a).natAbs
    let dy := if p.side == .sente then (rank a : Int) - rank b else (rank b : Int) - rank a
    let kingStep := dx ≤ 1 && dy.natAbs ≤ 1
    let goldStep := kingStep && (dx == 0 || dy ≥ 0)
    let diagonal := dx == dy.natAbs
    let straight := dx == 0 || dy == 0
    match p.kind with
    | .king => kingStep
    | .rook => (p.promoted && kingStep) || (straight && clear board a b)
    | .bishop => (p.promoted && kingStep) || (diagonal && clear board a b)
    | .gold => goldStep
    | .silver => if p.promoted then goldStep else kingStep && (dy == 1 || diagonal)
    | .knight => if p.promoted then goldStep else dx == 1 && dy == 2
    | .lance => if p.promoted then goldStep else dx == 0 && dy > 0 && clear board a b
    | .pawn => if p.promoted then goldStep else dx == 0 && dy == 1

def kingSquare (board : Board) (s : Side) : Option Square :=
  squares.find? fun sq => board.get sq == some ⟨s, .king, false⟩

def checked (board : Board) (s : Side) : Bool :=
  match kingSquare board s with
  | none => true
  | some target => squares.any fun a =>
    match board.get a with
    | some p => p.side != s && attacks board p a target
    | none => false

inductive Move where
  | slide (src dst : Square) (promote : Bool)
  | drop (kind : Kind) (dst : Square)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

def slide? (pos : Position) (src dst : Square) (promote : Bool) : Option Position :=
  match pos.board.get src with
  | none => none
  | some p =>
    let target := pos.board.get dst
    let canLand := !target.any fun q => q.side == p.side || q.kind == .king
    let canChoose := if promote then
        !p.promoted && p.kind.canPromote && (inCamp p.side src || inCamp p.side dst)
      else p.promoted || !deadRank p.side p.kind dst
    let moved := { p with promoted := p.promoted || promote }
    let board := (pos.board.set src.val none src.isLt).set dst.val (some moved) dst.isLt
    let hands := match target with
      | none => pos.hands
      | some q => setCount pos.hands p.side q.kind (countInHand pos.hands p.side q.kind + 1)
    if p.side == pos.turn && canLand && canChoose && attacks pos.board p src dst &&
        !checked board p.side then some ⟨p.side.other, board, hands⟩ else none

private def canSlide (pos : Position) : Bool :=
  squares.any fun a =>
    (pos.board.get a).any fun p => p.side == pos.turn && squares.any fun b =>
      (slide? pos a b false).isSome || (slide? pos a b true).isSome

private def pawnInFile (board : Board) (s : Side) (dst : Square) : Bool :=
  squares.any fun a => column a == column dst && board.get a == some ⟨s, .pawn, false⟩

def drop? (pos : Position) (kind : Kind) (dst : Square) : Option Position :=
  let s := pos.turn
  let count := countInHand pos.hands s kind
  let p : Piece := ⟨s, kind, false⟩
  let board := pos.board.set dst.val (some p) dst.isLt
  let after : Position := ⟨s.other, board, setCount pos.hands s kind (count - 1)⟩
  -- An adjacent pawn check cannot be answered by a drop.
  let pawnMate := kind == .pawn && (kingSquare board s.other).any (attacks board p dst)
    && !canSlide after
  if count > 0 && (pos.board.get dst).isNone && !deadRank s kind dst &&
      (kind != .pawn || !pawnInFile pos.board s dst) &&
      !checked board s && !pawnMate then some after else none

def play? (pos : Position) : Move → Option Position
  | .slide a b promote => slide? pos a b promote
  | .drop k dst => drop? pos k dst

def slidesFrom (pos : Position) (a : Square) : List Move :=
  if (pos.board.get a).any (fun p => p.side == pos.turn) then
    squares.flatMap fun b => [.slide a b false, .slide a b true]
  else []

def dropsOf (pos : Position) (k : Kind) : List Move :=
  if countInHand pos.hands pos.turn k > 0 then squares.map (.drop k) else []

def candidates (pos : Position) : List Move :=
  squares.flatMap (slidesFrom pos) ++ droppable.flatMap (dropsOf pos)

def continuations (pos : Position) : List (Move × Position) :=
  (candidates pos).filterMap fun m => (play? pos m).map (m, ·)

def givesCheck (after : Position) : Bool := checked after.board after.turn

end Shogi
