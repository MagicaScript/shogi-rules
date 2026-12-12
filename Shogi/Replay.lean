import Shogi.Game

/-!
Plans may react to every branch of every previous round. Both roles have
access to the same public history. A replay swaps seats and resets the board.
-/

namespace Shogi

abbrev Plan := List Bool → Bool
abbrev MatchPlan := List (List Bool) → Plan

private def descend (p : Plan) (b : Bool) : Plan := fun path => p (b :: path)

private def join (b : Bool) (left right : Plan) : Plan
  | [] => b
  | false :: path => left path
  | true :: path => right path

private def idle : Plan := fun _ => false

@[simp] private theorem descend_join_left (b : Bool) (l r : Plan) :
    descend (join b l r) false = l := rfl

@[simp] private theorem descend_join_right (b : Bool) (l r : Plan) :
    descend (join b l r) true = r := rfl

@[simp] private theorem join_empty (b : Bool) (l r : Plan) :
    join b l r [] = b := rfl

/-- Return the outcome and the path of branch choices. -/
def Tree.play (seat : Side) (us them : Plan) : Tree → Result × List Bool
  | .done r => (r, [])
  | .choice mover l r =>
    if (if seat = mover then us else them) [] then
      let out := r.play seat (descend us true) (descend them true)
      (out.1, true :: out.2)
    else
      let out := l.play seat (descend us false) (descend them false)
      (out.1, false :: out.2)

theorem Tree.play_swap (t : Tree) (s : Side) (us them : Plan) :
    t.play s.other them us = t.play s us them := by
  induction t generalizing us them with
  | done => rfl
  | choice mover l r ihl ihr =>
    have e : (if s.other = mover then them else us) = (if s = mover then us else them) := by
      cases s <;> cases mover <;> rfl
    rw [play, play, e, ihl, ihr]

theorem Tree.strategy_iff (t : Tree) (s : Side) (goal : Result → Prop) :
    t.guarantees s goal ↔ ∃ p, ∀ q, goal (t.play s p q).1 := by
  induction t with
  | done r =>
    constructor
    · exact fun h => ⟨idle, fun _ => h⟩
    · rintro ⟨p, hp⟩
      exact hp idle
  | choice mover l r ihl ihr =>
    rw [guarantees, ihl, ihr]
    by_cases e : s = mover
    · rw [ite_eq_left e]
      constructor
      · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
        · refine ⟨join false p idle, fun q => ?_⟩
          simpa only [play, ite_eq_left e, join_empty, Bool.false_eq_true, ite_false, descend_join_left]
            using hp (descend q false)
        · refine ⟨join true idle p, fun q => ?_⟩
          simpa only [play, ite_eq_left e, join_empty, ite_true, descend_join_right]
            using hp (descend q true)
      · rintro ⟨p, hp⟩
        cases first : p [] with
        | false =>
          left
          refine ⟨descend p false, fun q => ?_⟩
          simpa only [play, ite_eq_left e, first, Bool.false_eq_true, ite_false, descend_join_left]
            using hp (join false q idle)
        | true =>
          right
          refine ⟨descend p true, fun q => ?_⟩
          simpa only [play, ite_eq_left e, first, ite_true, descend_join_right]
            using hp (join true idle q)
    · rw [ite_eq_right e]
      constructor
      · rintro ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩
        refine ⟨join false p p', fun q => ?_⟩
        cases first : q [] with
        | false =>
          simpa only [play, ite_eq_right e, first, Bool.false_eq_true, ite_false, descend_join_left]
            using hp (descend q false)
        | true =>
          simpa only [play, ite_eq_right e, first, ite_true, descend_join_right]
            using hp' (descend q true)
      · rintro ⟨p, hp⟩
        refine ⟨⟨descend p false, fun q => ?_⟩, ⟨descend p true, fun q => ?_⟩⟩
        · simpa only [play, ite_eq_right e, join_empty, Bool.false_eq_true, ite_false, descend_join_left]
            using hp (join false q idle)
        · simpa only [play, ite_eq_right e, join_empty, ite_true, descend_join_right]
            using hp (join true idle q)

def seat (s : Side) (n : Nat) : Side := if n % 2 = 0 then s else s.other

@[simp] theorem seat_flip (s : Side) (n : Nat) : seat s.other n = (seat s n).other := by
  unfold seat
  split <;> rfl

/-- Most recent round first. Entries after a decisive result are never consulted. -/
def record (t : Tree) (s : Side) (us them : MatchPlan) : Nat → List (List Bool)
  | 0 => []
  | n + 1 =>
    let past := record t s us them n
    (t.play (seat s n) (us past) (them past)).2 :: past

def roundResult (t : Tree) (s : Side) (us them : MatchPlan) (n : Nat) : Result :=
  let past := record t s us them n
  (t.play (seat s n) (us past) (them past)).1

theorem record_length (t : Tree) (s : Side) (us them : MatchPlan) (n : Nat) :
    (record t s us them n).length = n := by
  induction n <;> simp_all [record]

theorem round_swap (t : Tree) (s : Side) (us them : MatchPlan) (n : Nat) :
    roundResult t s.other them us n = roundResult t s us them n := by
  have same : record t s.other them us n = record t s us them n := by
    induction n <;> simp_all [record, Tree.play_swap]
  simp only [roundResult, same, seat_flip, Tree.play_swap]

def MatchWin (s : Side) (t : Tree) : Prop :=
  ∃ us, ∀ them, ∃ n, (∀ k < n, roundResult t s us them k = .neutral) ∧
    roundResult t s us them n = .win (seat s n)

def MatchSafe (s : Side) (t : Tree) : Prop :=
  ∃ us, ∀ them n, (∀ k < n, roundResult t s us them k = .neutral) →
    roundResult t s us them n ≠ .win (seat s n).other

theorem match_safe_iff (s : Side) (t : Tree) :
    MatchSafe s t ↔ t.value ≠ .win s.other := by
  constructor
  · rintro ⟨us, h⟩
    rw [← Tree.avoids_defeat_iff, Tree.strategy_iff]
    exact ⟨us [], fun q => h (fun _ => q) 0 (by simp)⟩
  intro safe
  by_cases win : t.value = .win s
  · obtain ⟨p, hp⟩ := (t.strategy_iff s _).mp ((t.wins_iff s).mpr win)
    refine ⟨fun _ => p, fun them n previous => ?_⟩
    have first : roundResult t s (fun _ => p) them 0 = .win s := hp (them [])
    cases n with
    | zero => rw [first]; cases s <;> decide
    | succ n =>
      have := previous 0 (by omega)
      rw [first] at this
      contradiction
  have both (role : Side) : ∃ p, ∀ q, (t.play role p q).1 ≠ .win role.other := by
    rw [← Tree.strategy_iff t role (fun r => r ≠ .win role.other), Tree.avoids_defeat_iff]
    cases s <;> cases role <;> first | exact safe | exact win
  obtain ⟨ps, hs⟩ := both .sente
  obtain ⟨pg, hg⟩ := both .gote
  let defense : Side → Plan := fun side => if side = .sente then ps else pg
  have holds (side : Side) (q : Plan) :
      (t.play side (defense side) q).1 ≠ .win side.other := by
    cases side with
    | sente => exact hs q
    | gote => exact hg q
  refine ⟨fun past => defense (seat s past.length), fun them n _ => ?_⟩
  simp only [roundResult, record_length]
  apply holds

theorem match_win_iff (s : Side) (t : Tree) :
    MatchWin s t ↔ t.value = .win s := by
  constructor
  · rintro ⟨us, win⟩
    apply Classical.byContradiction
    intro denied
    have safe : MatchSafe s.other t := (match_safe_iff _ _).mpr (by simpa using denied)
    obtain ⟨them, avoid⟩ := safe
    obtain ⟨n, previous, finish⟩ := win them
    have before : ∀ k < n, roundResult t s.other them us k = .neutral := by
      simpa only [round_swap] using previous
    have := avoid us n before
    simp only [round_swap, seat_flip, Side.other_other] at this
    exact this finish
  · intro win
    obtain ⟨p, hp⟩ := (t.strategy_iff s _).mp ((t.wins_iff s).mpr win)
    exact ⟨fun _ => p, fun them => ⟨0, by simp, hp (them [])⟩⟩

end Shogi
