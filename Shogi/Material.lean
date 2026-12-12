import Shogi.Board

namespace Shogi

private def occupied : Option Piece → Nat
  | none => 0
  | some _ => 1

def Position.material (p : Position) : Nat :=
  (p.board.toList.map occupied).sum + p.hands.toList.sum

theorem initial_material : initial.material = 40 := by decide +kernel

private theorem replace_sum {l : List Nat} {i : Nat} (hi : i < l.length) (x : Nat) :
    (l.set i x).sum + l[i] = l.sum + x := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      have := ih hi
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      omega

private theorem replace_occupant (b : Board) (sq : Square) (x : Option Piece) :
    ((b.set sq.val x sq.isLt).toList.map occupied).sum + occupied (b.get sq)
      = (b.toList.map occupied).sum + occupied x := by
  have e := replace_sum (l := b.toList.map occupied) (i := sq.val)
    (by simp) (occupied x)
  rw [Vector.toList_set, List.map_set]
  simp only [List.getElem_map, Vector.getElem_toList] at e
  exact e

private theorem replace_hand (h : Hands) (s : Side) (k : Kind) (hk : k ≠ .king) (x : Nat) :
    (setCount h s k x).toList.sum + countInHand h s k = h.toList.sum + x := by
  have e := replace_sum (l := h.toList) (i := (pocket s k).val) (by simp) x
  simp only [setCount, countInHand, beq_iff_eq, hk, ite_false, Vector.toList_set]
  simp only [Vector.getElem_toList] at e
  exact e

private theorem slide_material (p q : Position) (a b : Square) (promotion : Bool)
    (h : slide? p a b promotion = some q) :
    q.material = p.material ∧ q.turn = p.turn.other := by
  unfold slide? at h
  cases ha : p.board.get a with
  | none => simp [ha] at h
  | some piece =>
    simp only [ha] at h
    obtain ⟨valid, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at valid
    obtain ⟨⟨⟨⟨hturn, htarget⟩, _⟩, hatt⟩, _⟩ := valid
    have hab : a.val ≠ b.val := by
      intro heq
      have he := Fin.ext heq
      simp [attacks, he] at hatt
    injection h with hq
    subst q
    refine ⟨?_, congrArg Side.other hturn⟩
    let m := { piece with promoted := piece.promoted || promotion }
    let mid := p.board.set a.val none a.isLt
    have empty := replace_occupant p.board a none
    have fill := replace_occupant mid b (some m)
    have hmid : mid.get b = p.board.get b :=
      Vector.getElem_set_ne a.isLt b.isLt hab
    rw [ha] at empty
    rw [hmid] at fill
    cases hb : p.board.get b with
    | none =>
      rw [hb] at fill
      simp only [occupied] at fill empty
      simp only [Position.material]
      dsimp [m, mid] at fill
      omega
    | some captured =>
      rw [hb] at fill htarget
      have hk : captured.kind ≠ .king := by
        intro he
        simp [he] at htarget
      have hand := replace_hand p.hands piece.side captured.kind hk
        (countInHand p.hands piece.side captured.kind + 1)
      simp only [occupied] at fill empty
      simp only [Position.material]
      dsimp [m, mid] at fill
      omega

private theorem drop_material (p q : Position) (k : Kind) (sq : Square)
    (h : drop? p k sq = some q) :
    q.material = p.material ∧ q.turn = p.turn.other := by
  unfold drop? at h
  simp only at h
  split at h
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at valid
    obtain ⟨⟨⟨⟨⟨count, hempty⟩, _⟩, _⟩, _⟩, _⟩ := valid
    have hk : k ≠ .king := by
      intro he
      simp [countInHand, he] at count
    injection h with hq
    subst q
    refine ⟨?_, rfl⟩
    have fill := replace_occupant p.board sq (some ⟨p.turn, k, false⟩)
    rw [hempty] at fill
    have hand := replace_hand p.hands p.turn k hk (countInHand p.hands p.turn k - 1)
    simp only [occupied] at fill
    simp only [Position.material]
    omega
  · contradiction

theorem play_invariants {p q : Position} {m : Move} (h : play? p m = some q) :
    q.material = p.material ∧ q.turn = p.turn.other := by
  cases m with
  | slide a b promotion => exact slide_material p q a b promotion h
  | drop k dst => exact drop_material p q k dst h

end Shogi
