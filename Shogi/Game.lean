import Shogi.Board

/-!
Single-board adjudication, with a replay valued as neutral.
The JSA conventions chosen for this model are documented in the research note.
-/

namespace Shogi

inductive Rules where
  | wcsc36 | jsa
  deriving DecidableEq, Repr

inductive Result where
  | win (side : Side)
  | neutral
  deriving DecidableEq, Repr

/-- Older positions in reverse chronological order, excluding the current one. -/
structure History where
  now : Position
  past : List Position
  deriving Repr

def start : History := ⟨initial, []⟩
def History.next (h : History) (p : Position) : History := ⟨p, h.now :: h.past⟩

def History.fourth (h : History) : Bool := h.past.count h.now ≥ 3

/-- The first occurrence supplies the starting position. Only moves *after*
    that occurrence enter the continuous-check test. -/
def checkingInterval (h : History) : List Position :=
  ((h.past.reverse ++ [h.now]).dropWhile (· != h.now)).tail

def alwaysCheckedBy (s : Side) (interval : List Position) : Bool :=
  interval.all fun p => p.turn == s || givesCheck p

def repetitionResult (h : History) : Result :=
  let interval := checkingInterval h
  match alwaysCheckedBy .sente interval, alwaysCheckedBy .gote interval with
  | true, false => .win .gote
  | false, true => .win .sente
  | _, _ => .neutral

/-- Number of friendly non-kings in the enemy camp, and eligible points. -/
def enteringCount (p : Position) : Nat × Nat :=
  let s := p.turn
  let handPoints := (droppable.map fun k => k.points * countInHand p.hands s k).sum
  squares.foldl (fun (pieces, score) sq =>
    match p.board.get sq with
    | some piece =>
      if inCamp s sq && piece.side == s && piece.kind != .king then
        (pieces + 1, score + piece.kind.points)
      else (pieces, score)
    | none => (pieces, score)) (0, handPoints)

def declarationPoints (rules : Rules) (s : Side) (points : Nat) : Option Result :=
  match rules with
  | .wcsc36 =>
    if points ≥ (if s == .sente then 28 else 27) then some (.win s) else none
  | .jsa =>
    if points ≥ 31 then some (.win s)
    else if points ≥ 24 then some .neutral else none

/-- Successful declarations only. Voluntary losses are omitted. -/
def declare? (rules : Rules) (h : History) : Option Result := do
  let p := h.now
  let s := p.turn
  guard (rules == .wcsc36 || h.past.length < 500)
  let king ← kingSquare p.board s
  guard (inCamp s king && !checked p.board s)
  let (n, points) := enteringCount p
  guard (n ≥ 10)
  declarationPoints rules s points

/-- At and after 500, only the end of a Gote turn can end the extension. -/
def atLimit (rules : Rules) (h : History) : Bool :=
  match rules with
  | .wcsc36 => h.past.length ≥ 320
  | .jsa => h.past.length ≥ 500 && h.now.turn == .sente && !givesCheck h.now

def adjudicate (rules : Rules) (h : History) (hasMove : Bool) : Option Result :=
  if !hasMove then some (.win h.now.turn.other)
  else if h.fourth then some (repetitionResult h)
  else if atLimit rules h then some .neutral
  else none

inductive Tree where
  | done (r : Result)
  | choice (s : Side) (left right : Tree)

def assemble (s : Side) : List Tree → Tree
  | [] => .done (.win s.other)
  | t :: ts => ts.foldl (.choice s) t

/-- At fuel zero, live nodes receive a neutral score. The artificial fallback
    is unreachable at either full horizon. -/
def explore (rules : Rules) (fuel : Nat) (h : History) : Tree :=
  let moves := continuations h.now
  match adjudicate rules h (!moves.isEmpty) with
  | some r => .done r
  | none =>
    match fuel with
    | 0 => .done .neutral
    | fuel' + 1 =>
      let replies := moves.map fun reply => explore rules fuel' (h.next reply.2)
      let options := match declare? rules h with
        | some r => .done r :: replies
        | none => replies
      assemble h.now.turn options

/-- The side chooses one child at its nodes and must cover both at rival nodes. -/
def Tree.guarantees (s : Side) (objective : Result → Prop) : Tree → Prop
  | .done r => objective r
  | .choice mover a b =>
    if s = mover then a.guarantees s objective ∨ b.guarantees s objective
    else a.guarantees s objective ∧ b.guarantees s objective

def Tree.value : Tree → Result
  | .done r => r
  | .choice s a b =>
    match a.value with
    | .win winner => if winner == s then .win s else b.value
    | .neutral => if b.value == .win s then .win s else .neutral

theorem Tree.wins_iff (s : Side) (t : Tree) :
    t.guarantees s (· = .win s) ↔ t.value = .win s := by
  induction t with
  | done => rfl
  | choice mover a b ha hb =>
    rw [guarantees, ha, hb, value]
    cases s <;> cases mover <;> cases a.value <;> cases b.value <;>
      repeat' first | (rename_i who; cases who) | decide

theorem Tree.avoids_defeat_iff (s : Side) (t : Tree) :
    t.guarantees s (· ≠ .win s.other) ↔ t.value ≠ .win s.other := by
  induction t with
  | done => rfl
  | choice mover a b ha hb =>
    rw [guarantees, ha, hb, value]
    cases s <;> cases mover <;> cases a.value <;> cases b.value <;>
      repeat' first | (rename_i who; cases who) | decide

theorem Tree.neutral_iff (t : Tree) :
    t.value = .neutral ↔
    t.guarantees .sente (· ≠ .win .gote) ∧ t.guarantees .gote (· ≠ .win .sente) := by
  have hs := avoids_defeat_iff .sente t
  have hg := avoids_defeat_iff .gote t
  simp only [Side.other] at hs hg
  rw [hs, hg]
  cases t.value with
  | win side => cases side <;> decide
  | neutral => decide

noncomputable def championship := explore .wcsc36 320 start

end Shogi
