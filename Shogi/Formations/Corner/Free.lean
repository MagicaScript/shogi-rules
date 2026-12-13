import Shogi.Formations.Corner.Free.Outside

/-!
Three unrestricted attacking moves, three ordinary board replies.
-/
namespace Shogi.Corner.Free
open Formations

/-- The defending king is safe before the first attack. Each response
    is chosen before the next attack, with no check requirement. -/
theorem three_board_replies {p : Position} (turn : p.turn = .sente)
    (initial : Three.Match p.board Three.start) (supply : Placement p.board)
    (hand : noHandBishop p) :
    checked p.board .gote = false ∧
    ∀ m q, play? p m = some q → Placement q.board →
      ∃ s t pr v, play? q (.slide s t pr) = some v ∧
      ∀ n w, play? v n = some w → Placement w.board →
        ∃ s₁ t₁ pr₁ v₁, play? w (.slide s₁ t₁ pr₁) = some v₁ ∧
        ∀ n₁ w₁, play? v₁ n₁ = some w₁ → Placement w₁.board → mobile w₁ := by
  have full := initial.intact_start
  have old := no_enemy_major supply full
  refine ⟨(two_replies turn full old).1,?_⟩
  intro m q done after
  have tr : Trace p q m := ⟨turn,done,after.kings⟩
  change firstReply q
  by_cases on : landing m ∈ letters
  case neg => exact outside_reply tr initial supply after hand on
  by_cases atA : landing m = 1
  · exact at_first_a tr initial old atA
  by_cases atD : landing m = 19
  case neg =>
    apply ordinary_path tr initial old hand
    simp [letters] at on
    simp
    grind
  by_cases quiet : checked q.board .gote = true
  · exact at_first_d tr initial old atD (.inl quiet)
  by_cases held : owns q.board 18
  · exact at_first_d tr initial old atD (.inr held)
  exact advance_knight tr initial old atD quiet held

end Shogi.Corner.Free
