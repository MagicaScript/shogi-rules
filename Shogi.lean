import Shogi.Example
import Shogi.Formations.CaptureFree
import Shogi.Formations.Corner
import Shogi.Formations.Corner.Checks
import Shogi.Formations.Corner.Free
import Shogi.Replay

namespace Shogi

/-- Choose a specific result and prove the corresponding proposition to
    determine the initial value of the WCSC36 model. -/
def ChampionshipOutcome (result : Result) : Prop := championship.value = result

/-- The no-agreement JSA board model. Neutral denotes replay. -/
def AssociationOutcome (result : Result) : Prop := association.value = result

theorem replay_win_iff (s : Side) :
    MatchWin s association ↔ AssociationOutcome (.win s) :=
  match_win_iff s association

theorem replay_neutral_iff :
    AssociationOutcome .neutral ↔ MatchSafe .sente association ∧ MatchSafe .gote association := by
  rw [match_safe_iff, match_safe_iff]
  unfold AssociationOutcome
  cases association.value with
  | win s => cases s <;> decide
  | neutral => decide

end Shogi
