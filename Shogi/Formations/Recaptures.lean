import Shogi.Histories

/-!
A sparse certificate for immediate recaptures. A reply is indexed by the
attacker's destination. Only the explicitly occupied and vacated squares
enter the test for danger after the reply.
-/

namespace Shogi.Formations

/-- A thin list of squares occupied by friends. The rest are unconstrained. -/
def held (b : Board) (s : Side) (fixed : List Square) : Prop :=
  ∀ x ∈ fixed, ∃ p : Piece, b.get x = some p ∧ p.side = s

/-- Offset along a rook, bishop or lance ray. -/
def atIndex (a b : Square) (j : Nat) : Nat :=
  let dx := (column b : Int) - column a
  let dy := (rank b : Int) - rank a
  let step := 9 * dy.sign + dx.sign
  ((a.val : Int) + step * ((j : Int) + 1)).toNat

def offsets (a b : Square) : List Nat :=
  let dx := (column b : Int) - column a
  let dy := (rank b : Int) - rank a
  List.range (max dx.natAbs dy.natAbs - 1)

def allows (b : Board) (a k : Square) : Bool :=
  (offsets a k).all fun i => (b.getD (atIndex a k i) none).isNone

def clearOn (fixed : List Square) (a k : Square) : Bool :=
  (offsets a k).all fun i => !(fixed.any fun x => x.val == atIndex a k i)

/-- Expose the path test as a parameter. The identity `factor` checks
    definitionally that this is the movement rule in the board model. -/
def attacksWith (hasPath : Bool) (p : Piece) (a b : Square) : Bool :=
  if a == b then false else
    let dx := ((column b : Int) - column a).natAbs
    let dy := if p.side == .sente then (rank a : Int) - rank b else (rank b : Int) - rank a
    let kingStep := dx ≤ 1 && dy.natAbs ≤ 1
    let goldStep := kingStep && (dx == 0 || dy ≥ 0)
    let diagonal := dx == dy.natAbs
    let straight := dx == 0 || dy == 0
    match p.kind with
    | .king => kingStep
    | .rook => (p.promoted && kingStep) || (straight && hasPath)
    | .bishop => (p.promoted && kingStep) || (diagonal && hasPath)
    | .gold => goldStep
    | .silver => if p.promoted then goldStep else kingStep && (dy == 1 || diagonal)
    | .knight => if p.promoted then goldStep else dx == 1 && dy == 2
    | .lance => if p.promoted then goldStep else dx == 0 && dy > 0 && hasPath
    | .pawn => if p.promoted then goldStep else dx == 0 && dy == 1

theorem factor (b : Board) (p : Piece) (a k : Square) :
    attacks b p a k = attacksWith (allows b a k) p a k := rfl

/-- The union of all enemy step and jump shapes and all slider rays.
    Unspecified squares are transparent to an enemy slider. -/
def potential (fixed : List Square) (us : Side) (a k : Square) : Bool :=
  let dx := ((column k : Int) - column a).natAbs
  let dy := if us.other == .sente then (rank a : Int) - rank k else (rank k : Int) - rank a
  (dx ≤ 1 && dy.natAbs ≤ 1) || (dx == 1 && dy == 2) ||
    ((dx == 0 || dy == 0 || dx == dy.natAbs) && clearOn fixed a k)

theorem open_if {b : Board} {s : Side} {fixed : List Square} (a k : Square)
    (h : held b s fixed) (ha : allows b a k = true) : clearOn fixed a k = true := by
  unfold clearOn
  unfold allows at ha
  rw [List.all_eq_true] at *
  intro i hi
  suffices (fixed.any fun x => x.val == atIndex a k i) = false by simp [this]
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨x, hx, hxi⟩ := List.any_eq_true.mp bad
  have eq : x.val = atIndex a k i := beq_iff_eq.mp hxi
  obtain ⟨p, hp, _⟩ := h x hx
  specialize ha i hi
  rw [←eq] at ha
  change b[x.val] = some p at hp
  simp [Vector.getD, x.isLt, hp] at ha

theorem attacks_imply {b : Board} {s : Side} {fixed : List Square} {p : Piece} {a k : Square}
    (h : held b s fixed) (enemy : p.side ≠ s)
    (check : attacks b p a k = true) : potential fixed s a k = true := by
  have opposite : p.side = s.other := by
    cases s <;> cases p <;> simp [Side.other] at * <;> grind [Side]
  have transfer := open_if a k h
  rw [factor] at check
  unfold attacksWith at check
  unfold potential
  split at check
  · contradiction
  · simp only [opposite] at check
    cases hk : p.kind <;> simp only [hk] at check <;> grind

/-- Every possible attacker is excluded by occupancy or geometry. -/
def shield (s : Side) (k : Square) (fixed empty : List Square) : Bool :=
  squares.all fun a => fixed.contains a || empty.contains a || !potential fixed s a k

theorem safe {b : Board} {s : Side} {k : Square} {fixed empty : List Square}
    (test : shield s k fixed empty = true) (occupied : held b s fixed)
    (gaps : ∀ a ∈ empty, b.get a = none) (king : kingSquare b s = some k) :
    checked b s = false := by
  unfold checked
  rw [king]
  simp only
  apply Bool.eq_false_iff.mpr
  intro attack
  obtain ⟨a, ha, danger⟩ := List.any_eq_true.mp attack
  cases cell : b.get a with
  | none => simp [cell] at danger
  | some p =>
    simp [cell] at danger
    have poss := attacks_imply occupied danger.1 danger.2
    have located := List.all_eq_true.mp test a ha
    simp [poss] at located
    rcases located with hx | hx
    · obtain ⟨q,hq,left⟩ := occupied a hx
      rw [cell] at hq
      have eq := Option.some.inj hq
      exact danger.1 (eq ▸ left)
    · have := gaps a hx
      simp [cell] at this

structure Reply where
  src : Square
  dst : Square
  kind : Kind

def cleared (b : Board) (s : Side) (r : Reply) : Board :=
  (b.set r.src.val none r.src.isLt).set r.dst.val (some ⟨s, r.kind, false⟩) r.dst.isLt

theorem at_cleared (b : Board) (s : Side) (r : Reply) (a : Square) :
    (cleared b s r).get a =
      if a = r.dst then some ⟨s, r.kind, false⟩ else if a = r.src then none else b.get a := by
  change (cleared b s r)[a.val] = if _ then _ else if _ then _ else b[a.val]
  simp [cleared, Vector.getElem_set, Fin.ext_iff, eq_comm]

/-- A step needs no intermediate square. No promotion is required or used.
    After a recapture only the departure square becomes known empty. -/
def certifies (s : Side) (k : Square) (fixed : List Square) (r : Reply) : Bool :=
  r.src != r.dst && r.kind != .king && !deadRank s r.kind r.dst &&
    (offsets r.src r.dst).isEmpty &&
    attacksWith true ⟨s, r.kind, false⟩ r.src r.dst &&
    shield s k (fixed.filter (· != r.src)) [r.src]

theorem usable {p : Position} {k : Square} {fixed : List Square} {r : Reply}
    (test : certifies p.turn k fixed r = true)
    (friendly : held p.board p.turn (fixed.filter (· != r.dst)))
    (source : p.board.get r.src = some ⟨p.turn, r.kind, false⟩)
    (target : ∃ q : Piece, p.board.get r.dst = some q ∧ q.side ≠ p.turn ∧ q.kind ≠ .king)
    (king : kingSquare p.board p.turn = some k) :
    (play? p (.slide r.src r.dst false)).isSome = true := by
  simp [certifies] at test
  obtain ⟨⟨⟨⟨⟨ne, notKing⟩, live⟩, adjacent⟩, step⟩, covered⟩ := test
  obtain ⟨q, enemy, enemySide, enemyKind⟩ := target
  have ctl : attacks p.board ⟨p.turn, r.kind, false⟩ r.src r.dst = true := by
    rw [factor]
    simpa [allows, adjacent] using step
  have survivors : held (cleared p.board p.turn r) p.turn (fixed.filter (· != r.src)) := by
    intro a ha
    simp at ha
    rw [at_cleared]
    by_cases eq : a = r.dst
    · simp [eq]
    · rw [ite_eq_right eq, ite_eq_right ha.2]
      exact friendly a (by simp [ha.1, eq])
  have empty : ∀ a ∈ [r.src], (cleared p.board p.turn r).get a = none := by
    simp [at_cleared, ne]
  have whereKing : kingSquare (cleared p.board p.turn r) p.turn = some k := by
    rw [← king]
    unfold kingSquare
    congr 1
    funext a
    rw [at_cleared]
    by_cases dst : a = r.dst
    · subst a
      apply Bool.eq_iff_iff.mpr
      simp [enemy, notKing]
      grind
    by_cases src : a = r.src
    · subst a
      simp [source, ne, notKing]
    simp [dst, src]
  have kept := safe covered survivors empty whereKing
  unfold cleared at kept
  simp [play?, slide?, source, enemy, enemySide, enemyKind, live, ctl, kept]

structure Plan where
  side : Side
  king : Square
  support : List Square
  replies : List Reply

def Plan.ring (plan : Plan) := plan.king :: plan.replies.map Reply.dst

def Plan.valid (plan : Plan) : Bool :=
  shield plan.side plan.king plan.ring [] &&
    plan.replies.all (certifies plan.side plan.king plan.support)

def Plan.present (plan : Plan) (b : Board) : Prop :=
  kingSquare b plan.side = some plan.king ∧ held b plan.side plan.ring ∧
    held b plan.side plan.support ∧ ∀ r ∈ plan.replies,
      b.get r.src = some ⟨plan.side, r.kind, false⟩

theorem Plan.initially_safe {plan : Plan} {b : Board} (valid : plan.valid = true)
    (present : plan.present b) : checked b plan.side = false :=
  by
    simp only [Plan.valid, Bool.and_eq_true] at valid
    exact safe valid.1 present.2.1 (by simp) present.1

def landing : Move → Square
  | .slide _ dst _ => dst
  | .drop _ dst => dst

/-- The only friendly unit that an enemy move can remove is the one at
    its destination. A king cannot be removed. -/
theorem preserves {p q : Position} {m : Move} (move : play? p m = some q) :
    q.turn = p.turn.other ∧ checked q.board p.turn = false ∧
    (∃ a : Piece, q.board.get (landing m) = some a ∧ a.side = p.turn) ∧
    ∀ x r, p.board.get x = some r → r.side = p.turn.other →
      (x ≠ landing m ∨ r.kind = .king) → q.board.get x = some r := by
  cases m with
  | slide a d prom =>
    simp only [landing, play?, slide?] at move ⊢
    cases src : p.board.get a with
    | none => simp [src] at move
    | some man =>
      simp only [src] at move
      obtain ⟨valid, move⟩ := Option.ite_none_right_eq_some.mp move
      simp only [Bool.and_eq_true, beq_iff_eq] at valid
      obtain ⟨⟨⟨⟨turn, landing_ok⟩, _⟩, _⟩, safeKing⟩ := valid
      injection move with hq
      subst q
      refine ⟨congrArg Side.other turn, ?_, ?_, ?_⟩
      · simpa only [turn, Bool.not_eq_true'] using safeKing
      · refine ⟨{man with promoted := man.promoted || prom}, ?_, turn⟩
        exact Vector.getElem_set_self d.isLt
      · intro x r cell enemy loc
        have ne : a ≠ x := by
          intro eq
          subst x
          rw [src] at cell
          have same := Option.some.inj cell
          subst r
          rw [turn] at enemy
          cases e : p.turn <;> simp [e, Side.other] at enemy
        have away : d ≠ x := by
          intro eq
          subst x
          simp only [ne_eq, not_true_eq_false, false_or] at loc
          simp [cell, loc] at landing_ok
        exact (Vector.getElem_set_ne d.isLt x.isLt (fun he => away (Fin.ext he))).trans
          ((Vector.getElem_set_ne a.isLt x.isLt (fun he => ne (Fin.ext he))).trans cell)
  | drop kind d =>
    simp only [play?, drop?] at move
    split at move
    · rename_i ok
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
      obtain ⟨⟨⟨⟨⟨_, vacant⟩, _⟩, _⟩, kingSafe⟩, _⟩ := ok
      injection move with hq
      subst q
      refine ⟨rfl, ?_, ⟨⟨p.turn,kind,false⟩,?_,rfl⟩,?_⟩
      · simpa using kingSafe
      · exact Vector.getElem_set_self d.isLt
      · intro x r cell _ _
        have away : d.val ≠ x.val := by
          intro eq
          have same := Fin.ext eq
          subst x
          simp [vacant] at cell
        exact (Vector.getElem_set_ne d.isLt x.isLt away).trans cell
    · contradiction

/-- King uniqueness and promotion status are among the completion conditions. -/
def ordinaryKings (b : Board) : Prop :=
  ∀ x r, b.get x = some r → r.kind = .king → kingSquare b r.side = some x

/-- An enemy cannot move its king to a listed destination, since the
    prescribed responder controls that square. -/
theorem Plan.intact_or_recapture {plan : Plan} {p q : Position} {m : Move} (valid : plan.valid = true)
    (present : plan.present p.board) (turn : p.turn.other = plan.side)
    (move : play? p m = some q) (normal : ordinaryKings q.board) :
    (held q.board plan.side plan.ring ∧ kingSquare q.board plan.side = some plan.king) ∨
     ∃ r ∈ plan.replies, (play? q (.slide r.src r.dst false)).isSome = true := by
  obtain ⟨next, enemySafe, ⟨attacker, landed, theirSide⟩, keep⟩ := preserves move
  rw [turn] at next keep
  have opposed : p.turn ≠ plan.side := by
    rw [← turn]
    cases p.turn <;> decide
  obtain ⟨king, ring, support, sources⟩ := present
  have royal : p.board.get plan.king = some ⟨plan.side,.king,false⟩ :=
    beq_iff_eq.mp (List.find?_eq_some_iff_append.mp king).1
  have stayed := keep plan.king _ royal rfl (.inr rfl)
  have royalAfter := normal plan.king _ stayed rfl
  change kingSquare q.board plan.side = some plan.king at royalAfter
  simp only [Plan.valid, Bool.and_eq_true, List.all_eq_true] at valid
  by_cases found : ∃ r ∈ plan.replies, landing m = r.dst
  case neg =>
    have intact : held q.board plan.side plan.ring := by
      intro x hx
      obtain ⟨piece, cell, side⟩ := ring x hx
      simp [Plan.ring] at hx
      rcases hx with eq | ⟨r, hr, eq⟩
      · subst x
        exact ⟨_,stayed,rfl⟩
      · subst x
        exact ⟨piece, keep r.dst _ cell side (.inl fun eq => found ⟨r,hr,eq.symm⟩),side⟩
    exact .inl ⟨intact,royalAfter⟩
  right
  obtain ⟨r, hr, dest⟩ := found
  have test := valid.2 r hr
  have separated : r.src ≠ r.dst := by
    simp [certifies] at test
    exact test.1.1.1.1.1
  rw [dest] at landed keep
  have source := keep r.src _ (sources r hr) rfl (.inl separated)
  have nonKing : attacker.kind ≠ .king := by
    intro royalCapture
    have attackedKing := normal r.dst _ landed royalCapture
    rw [theirSide] at attackedKing
    have controls : attacks q.board ⟨plan.side, r.kind, false⟩ r.src r.dst = true := by
      simp [certifies] at test
      rw [factor]
      simpa [allows, test.1.1.2] using test.1.2
    have bad : checked q.board p.turn = true := by
      unfold checked
      rw [attackedKing]
      refine List.any_eq_true.mpr ⟨r.src,by simp [squares],?_⟩
      simp [source, controls, Ne.symm opposed]
    simp [bad] at enemySafe
  have friends : held q.board plan.side (plan.support.filter (· != r.dst)) := by
    intro x hx
    simp at hx
    obtain ⟨f,cell,side⟩ := support x hx.1
    exact ⟨f, keep x f cell side (.inl hx.2),side⟩
  rw [← next] at friends test source royalAfter
  exact ⟨r,hr,usable test friends source
    ⟨attacker,landed,by rw [theirSide,next]; exact opposed,nonKing⟩ royalAfter⟩

theorem Plan.respond {plan : Plan} {p q : Position} {m : Move} (valid : plan.valid = true)
    (present : plan.present p.board) (turn : p.turn.other = plan.side)
    (move : play? p m = some q) (normal : ordinaryKings q.board) (check : checked q.board q.turn = true) :
    ∃ r ∈ plan.replies, (play? q (.slide r.src r.dst false)).isSome = true := by
  rcases Plan.intact_or_recapture valid present turn move normal with ⟨intact,royal⟩ | done
  · simp only [Plan.valid, Bool.and_eq_true] at valid
    have safeNow := safe valid.1 intact (by simp) royal
    simp [(preserves move).1, turn, safeNow] at check
  · exact done

def Plan.marked (plan : Plan) (b : Board) : Bool :=
  let friend := fun x : Square => (b.get x).any fun p => p.side == plan.side
  kingSquare b plan.side == some plan.king && plan.ring.all friend &&
    plan.support.all friend && plan.replies.all fun r =>
      b.get r.src == some ⟨plan.side, r.kind, false⟩

theorem Plan.marked_iff (plan : Plan) (b : Board) :
    plan.marked b = true ↔ plan.present b := by
  simp [Plan.marked, Plan.present, held, List.all_eq_true, Option.any_eq_true, and_assoc]

-- 2h4h 3c3d 7i6h 2b7g 8h7g 1c1d B*5h
def senteLine : List Move :=
  [.slide 70 68 false, .slide 24 33 false, .slide 74 66 false, .slide 16 56 false,
   .slide 64 56 false, .slide 26 35 false, .drop .bishop 67]

-- 7g7f 8b6b 8h3c 2b3c 9g9f 3c4b 8g8f B*5b
def goteLine : List Move :=
  [.slide 56 47 false, .slide 10 12 false, .slide 64 24 false, .slide 16 24 false,
   .slide 54 45 false, .slide 24 14 false, .slide 55 46 false, .drop .bishop 13]

def sente : Plan := ⟨.sente, 76, [76,75,77,59,57,68,67,66,58,78],
  [⟨67,77,.bishop⟩, ⟨67,75,.bishop⟩, ⟨67,59,.bishop⟩, ⟨67,57,.bishop⟩,
   ⟨77,68,.gold⟩, ⟨77,67,.gold⟩, ⟨56,66,.bishop⟩]⟩

def gote : Plan := ⟨.gote, 4, [4,3,5,21,23,12,13,14,22,2,6],
  [⟨13,3,.bishop⟩, ⟨13,5,.bishop⟩, ⟨13,21,.bishop⟩, ⟨13,23,.bishop⟩,
   ⟨3,12,.gold⟩, ⟨3,13,.gold⟩, ⟨5,14,.gold⟩]⟩

end Shogi.Formations
