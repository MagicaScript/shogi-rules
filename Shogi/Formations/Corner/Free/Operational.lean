import Shogi.Formations.Corner.Free.Routes

/-! The bishop-hand condition is needed only for pattern II. A quiet
second move must not leave a bishop pinning the guard on c there. -/
namespace Shogi.Corner.Free
open Formations

variable {p q : Position} {m : Move} {r : Rays} {f : Frame} {j : Branch}

def noHandBishop (p : Position) := countInHand p.hands .sente .bishop = 0

theorem no_bishop_after (tr : Trace p q m) (clean : noAttackingMajor p.board)
    (hand : noHandBishop p) :
    ∀ x u, q.board.get x = some u → u.side = .sente → u.kind ≠ .bishop := by
  intro x u here them kind
  by_cases atX : x = landing m
  case neg => exact (Three.only_new_major tr clean x u atX here them).2 kind
  subst x
  have done := tr.done
  cases m with
  | drop k t =>
    simp only [play?,drop?] at done
    split at done
    next good =>
      injection done with eq
      subst q
      simp only [landing] at here
      change (p.board.set t.val (some ⟨p.turn,k,false⟩) t.isLt)[t.val] = some u at here
      simp at here
      subst u
      simp [noHandBishop] at hand
      change k = .bishop at kind
      simp [kind,tr.turn,hand] at good
    contradiction
  | slide a t pr =>
    simp only [play?,slide?] at done
    cases src : p.board.get a with
    | none => simp [src] at done
    | some piece =>
      simp only [src] at done
      obtain ⟨_,done⟩ := Option.ite_none_right_eq_some.mp done
      injection done with eq
      subst q
      change (updated p.board a t {piece with promoted := piece.promoted || pr}).get t = some u at here
      simp [updated_at] at here
      subst u
      exact (clean a piece src them).2 kind

theorem no_bishop_change {h : Hands} {s : Side} {k : Kind} (n : Nat)
    (ignore : s ≠ .sente ∨ k ≠ .bishop) :
    countInHand (setCount h s k n) .sente .bishop = countInHand h .sente .bishop := by
  cases s <;> cases k <;> simp [countInHand,setCount,pocket] at ignore ⊢ <;>
    apply Vector.getElem_set_ne <;> decide

theorem preserve_hand (old : noHandBishop p) (done : play? p m = some q)
    (miss : p.turn ≠ .sente ∨ ∀ u, p.board.get (landing m) = some u → u.kind ≠ .bishop) :
    noHandBishop q := by
  cases m with
  | drop k t =>
    simp only [play?,drop?] at done
    split at done
    next good =>
      injection done with eq
      subst q
      simp only [noHandBishop] at old ⊢
      rw [no_bishop_change]
      · exact old
      by_cases side : p.turn = .sente
      · right
        intro kind
        simp [kind,side,old] at good
      exact .inl side
    contradiction
  | slide a t pr =>
    simp only [play?,slide?] at done
    cases src : p.board.get a with
    | none => simp [src] at done
    | some piece =>
      simp only [src] at done
      obtain ⟨valid,done⟩ := Option.ite_none_right_eq_some.mp done
      simp only [Bool.and_eq_true,beq_iff_eq] at valid
      have side := valid.1.1.1.1
      injection done with eq
      subst q
      simp only [noHandBishop] at old ⊢
      cases taken : p.board.get t with
      | none => exact old
      | some u =>
        simp only
        rw [no_bishop_change]
        · exact old
        rw [side]
        exact miss.imp_right fun h => h u taken

theorem no_rays (clean : noAttackingMajor p.board) : limited p.board noRays := by
  intro x u here side
  have facts := clean x u here side
  exact ⟨fun k => (facts.1 k).elim,fun k => (facts.2 k).elim⟩

theorem third (h : Fits p.board f)
    (rays : limited p.board r) (tested : ready f r = true) (tr : Trace p q m) : mobile q := by
  have facing := attacked (quiet:=false) (allowB:=true) tr h rays (by simp) (by simp)
  have valid := List.all_eq_true.mp tested _ (zone_ok (landing m)).1
  obtain ⟨a,_,ok⟩ := List.any_eq_true.mp valid
  obtain ⟨v,done,_⟩ := facing.reply ok
  exact ⟨_,_,false,v,done⟩

def finalReply (q : Position) : Prop :=
  ∃ s t pr v, play? q (.slide s t pr) = some v ∧
    ∀ n w, play? v n = some w → Placement w.board → mobile w

def twoLeft (p : Position) : Prop :=
  ∀ m q, play? p m = some q → Placement q.board → finalReply q

def quietMove (q : Position) := !checked q.board .gote

theorem use_table (turn : p.turn = .sente) (h : Fits p.board j.frame)
    (clean : noAttackingMajor p.board) (hand : j = .ordinary → noHandBishop p)
    (rare : ∀ m q, Trace p q m → exceptional j (zone (landing m)) (quietMove q) = true →
      finalReply q) : twoLeft p := by
  intro m q played normal
  have tr : Trace p q m := ⟨turn,played,normal.kings⟩
  have route := all_routes j
  simp only [routes,List.all_eq_true] at route
  have thisPath := route _ (zone_ok (landing m)).1 (quietMove q) (by cases quietMove q <;> simp)
  rcases Bool.or_eq_true_iff.mp thisPath with special|general
  · exact rare m q tr special
  have facing := attacked (quiet:=quietMove q) (allowB:=j != .ordinary) tr h (no_rays clean)
    (by simp [quietMove]) (by
      intro no
      exact no_bishop_after tr clean (hand (by simpa using no)))
  obtain ⟨step,pass⟩ := Bool.and_eq_true_iff.mp general
  obtain ⟨v,done,next,pattern,light⟩ := facing.reply step
  exact ⟨_,_,false,v,done,fun _ _ action norm =>
    third pattern light pass ⟨next,action,norm.kings⟩⟩

end Shogi.Corner.Free
