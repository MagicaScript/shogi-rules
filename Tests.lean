import Shogi

open Shogi

/-! These computations are regression tests. Theorems are in the Shogi library. -/

private def nextLayer (positions : List Position) : List Position :=
  positions.flatMap fun p => (continuations p).map Prod.snd

private def perft : Bool := Id.run do
  let first := nextLayer [initial]
  let second := nextLayer first
  let third := nextLayer second
  return first.length == 30 && second.length == 900 && third.length == 25470 &&
    (third.filter givesCheck).length == 48

#guard perft
#guard Example.certify .wcsc36
#guard Example.certify .jsa

private def repeatOpening : Bool :=
  let turns : List Move := [.slide 76 67 false, .slide 4 13 false, .slide 67 76 false, .slide 13 4 false]
  let result := follow .wcsc36 start (turns ++ turns ++ turns)
  result.any fun h => h.now == initial && h.fourth && repetitionResult h == .neutral &&
    (follow .wcsc36 h turns).isNone

#guard repeatOpening

-- Here the fourth occurrence is delivered by a checking move.
private def checkingFinish : Bool :=
  let setup : List Move := [.slide 56 47 false, .slide 24 33 false,
    .slide 64 24 true, .slide 4 13 false, .slide 24 23 false]
  let repeated : List Move := [.slide 13 4 false, .slide 23 24 false,
    .slide 4 13 false, .slide 24 23 false]
  (follow .jsa start (setup ++ repeated ++ repeated ++ repeated)).any fun h =>
    h.fourth && givesCheck h.now && repetitionResult h == .win .gote

#guard checkingFinish

private def fixture (turn : Side) (pieces : List (Square × Piece)) : Position where
  turn := turn
  board := pieces.foldl (fun b (sq, piece) => b.set sq.val (some piece) sq.isLt)
    (Vector.replicate 81 none)
  hands := Vector.replicate 14 0

private def withHand (p : Position) (k : Kind) (n : Nat) : Position :=
  { p with hands := setCount p.hands p.turn k n }

private def pawnTest (extra : List (Square × Piece)) : Position :=
  withHand (fixture .sente ([(72, ⟨.sente, .king, false⟩), (8, ⟨.gote, .king, false⟩),
    (26, ⟨.sente, .gold, false⟩)] ++ extra)) .pawn 1

#guard (play? (pawnTest []) (.drop .pawn 17)).isSome
#guard (play? (pawnTest [(34, ⟨.sente, .rook, false⟩)]) (.drop .pawn 17)).isNone
#guard (play? (pawnTest [(53, ⟨.sente, .pawn, false⟩)]) (.drop .pawn 17)).isNone
#guard (play? (pawnTest [(53, ⟨.sente, .pawn, true⟩)]) (.drop .pawn 17)).isSome
#guard (play? (pawnTest []) (.drop .pawn 0)).isNone
#guard (play? (withHand (pawnTest []) .knight 1) (.drop .knight 9)).isNone

private def captureExample := fixture .sente [
  (72, ⟨.sente, .king, false⟩), (8, ⟨.gote, .king, false⟩),
  (9, ⟨.sente, .lance, false⟩), (0, ⟨.gote, .bishop, true⟩)]

#guard (play? captureExample (.slide 9 0 false)).isNone
#guard (play? captureExample (.slide 9 0 true)).any fun after =>
  after.board.get 0 == some ⟨.sente, .lance, true⟩ && countInHand after.hands .sente .bishop == 1

private def pinned := fixture .sente [
  (72, ⟨.sente, .king, false⟩), (8, ⟨.gote, .king, false⟩),
  (9, ⟨.sente, .gold, false⟩), (0, ⟨.gote, .rook, false⟩)]

#guard (play? pinned (.slide 9 10 false)).isNone
#guard (play? pinned (.slide 9 0 false)).isSome

#guard declarationPoints .wcsc36 .sente 27 == none
#guard declarationPoints .wcsc36 .sente 28 == some (.win .sente)
#guard declarationPoints .wcsc36 .gote 27 == some (.win .gote)
#guard declarationPoints .jsa .sente 23 == none
#guard declarationPoints .jsa .sente 24 == some .neutral
#guard declarationPoints .jsa .gote 30 == some .neutral
#guard declarationPoints .jsa .gote 31 == some (.win .gote)

private def entered : Position :=
  withHand (fixture .sente (
    [(0, ⟨.sente, .king, false⟩), (80, ⟨.gote, .king, false⟩),
     (1, ⟨.sente, .bishop, true⟩), (28, ⟨.sente, .rook, true⟩)] ++
    ([2,3,4,5,6,7,8,9,10] : List Square).map fun sq => (sq, ⟨.sente, .pawn, true⟩))) .pawn 9

-- A promoted rook outside the camp is worth zero. The horse in camp is worth five.
#guard enteringCount entered == (10, 23)
#guard declare? .jsa ⟨entered, []⟩ == none
#guard declare? .jsa ⟨withHand entered .rook 1, []⟩ == some .neutral
#guard declare? .wcsc36 ⟨withHand entered .rook 1, []⟩ == some (.win .sente)
#guard declare? .jsa ⟨withHand entered .rook 1, List.replicate 500 initial⟩ == none

private def inCheck := fixture .sente [
  (72, ⟨.sente, .king, false⟩), (8, ⟨.gote, .king, false⟩), (0, ⟨.gote, .rook, false⟩)]

-- Synthetic boundary histories isolate the priority of each terminal rule.
#guard adjudicate .wcsc36 ⟨inCheck, List.replicate 319 initial⟩ true == none
#guard adjudicate .wcsc36 ⟨inCheck, List.replicate 320 initial⟩ true == some .neutral
#guard adjudicate .wcsc36 ⟨inCheck, List.replicate 320 initial⟩ false == some (.win .gote)
#guard atLimit .jsa ⟨initial, List.replicate 500 initial⟩
#guard !atLimit .jsa ⟨inCheck, List.replicate 500 initial⟩
#guard !atLimit .jsa ⟨{ initial with turn := .gote }, List.replicate 501 initial⟩
#guard atLimit .jsa ⟨initial, List.replicate 502 initial⟩

#print axioms Shogi.replay_win_iff
#print axioms Shogi.replay_neutral_iff
#print axioms Shogi.root_stable
#print axioms Shogi.continuation_iff
#print axioms Shogi.continuations_unique
#print axioms Shogi.Formations.Plan.respond
#print axioms Shogi.Formations.four_turns_suffice
#print axioms Shogi.Formations.CaptureFree.six_turns_suffice
#print axioms Shogi.Corner.five_files
#print axioms Shogi.Corner.two_board_replies
#print axioms Shogi.Corner.Three.two_checks_then_any
#print axioms Shogi.Corner.Three.combined_replies
#print axioms Shogi.Corner.Free.three_board_replies
