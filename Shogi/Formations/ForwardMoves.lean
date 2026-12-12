import Shogi.Formations.Recaptures

/-!
A non-king piece in the designated files can step straight forward
unless it is an unpromoted bishop or knight. Promotion on a dead rank
is allowed for, as is a capture on the forward square.
-/

namespace Shogi.Formations

def friend (b : Board) (s : Side) (x : Square) : Bool :=
  (b.get x).any fun p => p.side == s

/-- The only kinds that can lack an ordinary forward step. -/
def still (p : Piece) : Bool :=
  !p.promoted && (p.kind == .knight || p.kind == .bishop)

def exception (b : Board) (s : Side) (x : Square) : Bool :=
  (b.get x).any fun p => p.side == s && still p

def ahead (s : Side) (a d : Square) : Bool :=
  column a == column d && if s == .sente then rank a == rank d + 1 else rank d == rank a + 1

theorem forward_control {man : Piece} {a d : Square} (b : Board)
    (step : ahead man.side a d = true) (can : still man = false) :
    attacks b man a d = true ∧ a ≠ d := by
  obtain ⟨side,kind,prom⟩ := man
  have different : a ≠ d := by
    intro same
    subst d
    simp [ahead] at step
  have emptyPath : offsets a d = [] := by
    simp [ahead] at step
    unfold offsets
    have dy : ((rank d : Int) - rank a).natAbs = 1 := by
      split at step <;> omega
    simp [dy, step.1]
  refine ⟨?_,different⟩
  rw [factor]
  simp [allows, emptyPath, attacksWith, different]
  simp [ahead] at step
  obtain ⟨same,forward⟩ := step
  rw [←same]
  have unit : (if side == .sente then (rank a : Int) - rank d else (rank d : Int) - rank a) = 1 := by
    cases side <;> simp_all <;> omega
  simp only [beq_iff_eq] at unit
  simp only [unit]
  cases kind <;> cases prom <;> simp_all [still]

/-- Vacating a knight-check square is safe if it stays empty and all
    other lines of attack remain closed. -/
def movable (plan : Plan) (a : Square) : Bool :=
  (a != plan.king) && (!(plan.ring.contains a) ||
    shield plan.side plan.king (plan.ring.filter (· != a)) [a])

def advanced (b : Board) (a d : Square) (man : Piece) : Board :=
  let up := man.promoted || deadRank man.side man.kind d
  (b.set a.val none a.isLt).set d.val (some {man with promoted := up}) d.isLt

theorem at_advanced (b : Board) (a d x : Square) (man : Piece) :
    (advanced b a d man).get x =
      if x = d then some {man with promoted := man.promoted || deadRank man.side man.kind d}
      else if x = a then none else b.get x := by
  change (advanced b a d man)[x.val] = if _ then _ else if _ then _ else b[x.val]
  simp [advanced, Vector.getElem_set, Fin.ext_iff, eq_comm]

def choice (man : Piece) (d : Square) : Bool :=
  !man.promoted && deadRank man.side man.kind d

theorem choice_good (p : Piece) (d : Square) :
    (if choice p d then !p.promoted && p.kind.canPromote && (inCamp p.side d)
      else p.promoted || !deadRank p.side p.kind d) = true := by
  obtain ⟨side,k,prom⟩ := p
  cases k <;> cases prom <;> simp [choice, deadRank, Kind.canPromote, inCamp] <;> grind

theorem legal_step {p : Position} {a d : Square} {man : Piece}
    (cell : p.board.get a = some man) (side : man.side = p.turn)
    (openTarget : ¬(p.board.get d).any (fun q => q.side == man.side || q.kind == .king) = true)
    (ctl : attacks p.board man a d = true)
    (clear : checked (advanced p.board a d man) man.side = false) :
    (play? p (.slide a d (choice man d))).isSome = true := by
  have choose := choice_good man d
  have legal : (if choice man d then !man.promoted && man.kind.canPromote &&
       (inCamp man.side a || inCamp man.side d)
      else man.promoted || !deadRank man.side man.kind d) = true := by
    split at choose <;> simp_all
  have promoted : (man.promoted || choice man d) =
      (man.promoted || deadRank man.side man.kind d) := by
    unfold choice
    cases man.promoted <;> simp
  unfold advanced at clear
  simp only [play?, slide?, cell, legal, promoted, clear, ctl]
  simpa [side] using openTarget

/-- If no board reply exists, a mobile defender must have a friendly
    piece immediately in front of it. -/
theorem must_fill {plan : Plan} {p : Position} {a d : Square}
    (active : plan.side = p.turn) (valid : plan.valid = true)
    (intact : held p.board plan.side plan.ring) (royal : kingSquare p.board plan.side = some plan.king)
    (kings : ordinaryKings p.board) (enemySafe : checked p.board p.turn.other = false)
    (spot : movable plan a = true) (step : ahead plan.side a d = true)
    (own : friend p.board plan.side a = true) (walks : exception p.board plan.side a = false)
    (stuck : ∀ x y up, (play? p (.slide x y up)).isSome = false) :
    friend p.board plan.side d = true := by
  simp [friend, Option.any_eq_true] at own
  obtain ⟨man,src,side⟩ := own
  have notKing : man.kind ≠ .king := by
    intro isKing
    have h := kings _ _ src isKing
    rw [side,royal] at h
    simp [movable] at spot
    exact spot.1 (Option.some.inj h).symm
  have mobile : still man = false := by simpa [exception,src,side] using walks
  rw [←side] at step
  obtain ⟨ctl,ne⟩ := forward_control p.board step mobile
  apply Classical.byContradiction
  intro notFilled
  have available : ¬(p.board.get d).any (fun q => q.side == man.side || q.kind == .king) = true := by
    intro bad
    simp [Option.any_eq_true] at bad
    obtain ⟨q,hq,foe⟩ := bad
    have theirSide : q.side = p.turn.other := by
      have diff : q.side ≠ plan.side := by
        intro same
        simp [friend,hq,same] at notFilled
      rw [active] at diff
      cases h : q.side <;> cases e : p.turn <;> simp_all [Side.other]
    have other : p.turn ≠ p.turn.other := by cases p.turn <;> decide
    have captureKing : q.kind = .king := by rw [side,active,theirSide] at foe; exact foe.resolve_left (Ne.symm other)
    have attacking := kings _ _ hq captureKing
    rw [theirSide] at attacking
    have badKing : checked p.board p.turn.other = true := by
      unfold checked
      rw [attacking]
      refine List.any_eq_true.mpr ⟨a,by simp [squares],?_⟩
      simp [src,ctl,side,active,other]
    simp [badKing] at enemySafe
  have whereKing : kingSquare (advanced p.board a d man) plan.side = some plan.king := by
    rw [←royal]
    unfold kingSquare
    congr 1
    funext x
    rw [at_advanced]
    by_cases dst : x = d
    · subst x
      apply Bool.eq_iff_iff.mpr
      simp [notKing]
      intro hit
      simp [friend,hit] at notFilled
    by_cases starts : x = a
    · subst x
      apply Bool.eq_iff_iff.mpr
      simp [src,ne]
      grind
    simp [dst,starts]
  have remains : ∀ x ∈ plan.ring, x ≠ a → ∃ f, (advanced p.board a d man).get x = some f ∧ f.side = plan.side := by
    intro x hx dif
    rw [at_advanced]
    by_cases dst : x = d
    · simp [dst,side]
    · rw [ite_eq_right dst,ite_eq_right dif]
      exact intact x hx
  have clear : checked (advanced p.board a d man) man.side = false := by
    rw [side]
    simp [movable] at spot
    rcases spot.2 with outside | guards
    · simp only [Plan.valid,Bool.and_eq_true] at valid
      exact safe valid.1 (fun x hx => remains x hx (fun eq => outside (eq ▸ hx))) (by simp) whereKing
    · exact safe guards (fun x hx => by simp at hx; exact remains x hx.1 hx.2)
        (by simp [at_advanced,ne]) whereKing
  have canMove := legal_step src (side.trans active) available ctl clear
  simp [stuck] at canMove

end Shogi.Formations
