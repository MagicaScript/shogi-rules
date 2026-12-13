import Shogi.Formations.Corner.Checks.Geometry

namespace Shogi.Corner.Three
open Formations

variable {b : Board} {p q : Position} {m : Move} {f : Pattern} {s t : Square}

/-- Every remaining hostile man is a minor piece or king. The barrier
    on b cuts the only possible outside lance attack. -/
theorem checker (royal : b.get 0 = some king) (barrier : owns b 9) (only : onlyAt b t)
    (remaining : ∀ x ∈ letters, x ≠ t → ∀ r, b.get x = some r → r.side = .gote)
    (danger : checked b .gote = true) :
    ∃ r, b.get t = some r ∧ r.side = .sente ∧ attacks b r t 0 = true := by
  unfold checked at danger
  rw [king_at_origin _ royal] at danger
  obtain ⟨x,hx,threat⟩ := List.any_eq_true.mp danger
  cases cell : b.get x with
  | none => simp [cell] at threat
  | some r =>
    simp [cell] at threat
    have side : r.side = .sente := by cases eq : r.side <;> simp [eq] at threat ⊢
    by_cases here : x = t
    · subst x
      exact ⟨r,cell,side,threat.2⟩
    have small := only x r here cell side
    have kinds : r.kind ∈ [Kind.king,.gold,.silver,.knight,.lance,.pawn] := by
      cases he : r.kind <;> simp [he] at small ⊢
    have occ : held b .gote [9] := by simpa [held,owns] using barrier
    have path := open_if x 0 occ
    have control := threat.2
    rw [factor] at control
    have test := minor_attack_origins
    simp only [minorAttackTest,List.all_eq_true] at test
    have mark := test x hx r.kind kinds r.promoted (by cases r.promoted <;> simp)
      (allows b x 0) (by cases allows b x 0 <;> simp)
    have eq : Piece.mk .sente r.kind r.promoted = r := by cases r; simp_all
    simp [eq,control] at mark
    rcases mark with bad | on
    · have := path bad.1
      simp_all
    exact (threat.1 (remaining x on here r cell)).elim

theorem checker_after (h : Match p.board f) (tr : Trace p q m)
    (ordinary : noAttackingMajor p.board) (notB : landing m ≠ 9)
    (danger : checked q.board .gote = true) :
    ∃ r, q.board.get (landing m) = some r ∧ r.side = .sente ∧
      attacks q.board r (landing m) 0 = true := by
  have blocker : owns q.board 9 := by
    rw [owns,h.preserved tr (by decide) (Ne.symm notB)]
    simpa [owns,h.cells 9 (by decide)] using h.barrier
  refine checker (tr.kept h.royal rfl (.inr rfl)) blocker (only_new_major tr ordinary)
    ?_ danger
  intro x hx apart r cell
  rw [h.preserved tr hx apart] at cell
  exact h.friend hx cell

def intercept (s : Square) : Square := if rank s == 0 then 1 else 10

theorem outside : ∀ x : Square, x ≠ 0 → x ∉ contacts →
    potential [9,intercept x] .gote x 0 = false := by decide +kernel

/-- The guard moves into a vacancy and keeps a blocker on the line of
    the possible rook or bishop drop. -/
def fillsSafely (pattern : Pattern) (i s t : Square) :=
  guard pattern s t && (pattern t).isNone && (shift pattern s t i).isSome

def outsideTest : Bool :=
  contacts.all fun u => contacts.all fun v => ([1,10] : List Square).all fun i =>
    guards.any fun s => guards.any fun t => fillsSafely (afterTwo u v) i s t

set_option maxHeartbeats 3000000 in
theorem outside_ok : outsideTest = true := by decide +kernel

theorem outside_step {u v z : Square} (first : u ∈ contacts) (second : v ∈ contacts) :
    ∃ s t, t ∈ letters ∧ guard (afterTwo u v) s t = true ∧ (afterTwo u v) t = none ∧
      (shift (afterTwo u v) s t (intercept z)).isSome = true := by
  have index : intercept z ∈ ([1,10] : List Square) := by
    unfold intercept
    split <;> decide
  have all := outside_ok
  simp only [outsideTest,List.all_eq_true] at all
  have hit := all u first v second _ index
  simp [List.any_eq_true,fillsSafely] at hit
  obtain ⟨s,_,t,inRing,⟨move,empty⟩,block⟩ := hit
  exact ⟨s,t,guard_letter inRing,move,empty,block⟩

theorem outside_reply {u v : Square} (first : u ∈ contacts) (second : v ∈ contacts)
    (h : Match p.board (afterTwo u v)) (tr : Trace p q m)
    (ordinary : noAttackingMajor p.board) (away : landing m ∉ letters) : mobile q := by
  let i := intercept (landing m)
  have inside : i ∈ letters := by unfold i intercept; split <;> decide
  obtain ⟨s,t,dest,active,openAt,block⟩ := outside_step (z:=landing m) first second
  obtain ⟨r,source,us,major,ctl⟩ := ready h tr active (.inr away)
  have fixed := moved_pattern h tr dest (.inr away) active source
  have only := (only_new_major tr ordinary).preserved (r:=r) (s:=s) (t:=t) us
  have safe : checked (updated q.board s t r) .gote = false := by
    apply Bool.eq_false_iff.mpr
    intro check
    obtain ⟨piece,here,enemy,attacks⟩ := checker fixed.royal fixed.barrier only
      (fun x own _ => fixed.line x own) check
    have both : held (updated q.board s t r) .gote [9,i] := by
      intro x hx
      simp at hx
      rcases hx with rfl|rfl
      · exact fixed.barrier
      exact fixed.held inside block
    have notKing : landing m ≠ 0 := by
      intro eq
      rw [eq,fixed.royal] at here
      simp at here
      subst piece
      contradiction
    have external : landing m ∉ contacts := fun atC => away (contact_letter atC)
    have bad := attacks_imply both (by simp [enemy]) attacks
    exact Bool.false_ne_true ((outside _ notKing external).symm.trans bad)
  have free : ¬owns q.board t := by
    have empty := h.preserved tr dest (by grind)
    simp [owns,empty,openAt]
  obtain ⟨w,done,_⟩ := take_step tr.context source us major.2 ctl free safe
  exact ⟨s,t,false,w,done⟩

end Shogi.Corner.Three
