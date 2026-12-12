import Shogi.Horizon

namespace Shogi

/-- Replay a supplied line. The next move itself witnesses that legal moves
    exist, avoiding a complete enumeration at each step. -/
def follow (rules : Rules) (h : History) : List Move → Option History
  | [] => some h
  | m :: rest =>
    if adjudicate rules h true = none then
      match play? h.now m with
      | none => none
      | some q => follow rules (h.next q) rest
    else none

theorem adjudicate_with_move {rules : Rules} {h : History} {m : Move} {q : Position}
    (legal : play? h.now m = some q) :
    adjudicate rules h (!(continuations h.now).isEmpty) = adjudicate rules h true := by
  have e : (continuations h.now).isEmpty = false := by
    have inside := (continuation_iff _ _ _).mpr legal
    cases hc : continuations h.now with
    | nil => simp [hc] at inside
    | cons => rfl
  rw [e]
  rfl

theorem follow_sound {rules : Rules} {before after : History} {line : List Move}
    (path : OnPath rules before) (moves : follow rules before line = some after) :
    OnPath rules after ∧ after.past.length = before.past.length + line.length := by
  induction line generalizing before with
  | nil =>
    simp [follow] at moves
    subst after
    exact ⟨path, rfl⟩
  | cons m rest ih =>
    rw [follow] at moves
    obtain ⟨live, moves⟩ := Option.ite_none_right_eq_some.mp moves
    cases legal : play? before.now m with
    | none => simp [legal] at moves
    | some q =>
      rw [legal] at moves
      have active : before.live rules := (adjudicate_with_move legal).trans live
      obtain ⟨reach, count⟩ := ih (.step path active ((continuation_iff _ _ _).mpr legal)) moves
      refine ⟨reach, ?_⟩
      simp only [History.next, List.length_cons] at count ⊢
      omega

end Shogi
