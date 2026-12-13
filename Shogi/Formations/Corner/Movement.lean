import Shogi.Formations.Corner.Tactics

/-!
An intact formation with no move forces all step and jump targets
to be friendly. Record the directions needed for counting files.
-/

namespace Shogi.Corner
section
open Formations

variable {p : Position} {s t : Square} {r : Piece}

theorem quiet_step_safe (full : intact p.board) (clean : noAttackingMajor p.board)
    (free : ¬ owns p.board t) (other : s ≠ 0) (separate : s ≠ 9) (us : r.side = .gote) :
    checked (updated p.board s t r) .gote = false := by
  obtain ⟨notKing,away⟩ := reserved full free
  have notBarrier : t ≠ 9 := by intro h; exact away (h.symm ▸ (by decide : (9 : Square) ∈ letters))
  apply safe_ordinary
  · simp [updated_at,Ne.symm notKing,Ne.symm other,full.1.royal]
  · exact ⟨knight,by simp [updated_at,Ne.symm notBarrier,Ne.symm separate,full.2],rfl⟩
  · exact clean_update clean us
  · intro x hx u cell
    have notTarget : x ≠ t := by grind
    by_cases origin : x = s
    · subst x
      simp [updated_at,notTarget] at cell
    simp [updated_at,notTarget,origin] at cell
    exact full.1.line x hx u cell

def promoteHere (r : Piece) (t : Square) := !r.promoted && deadRank .gote r.kind t

theorem choose_promotion (side : r.side = .gote) (target : Square) :
    (if promoteHere r target then
      (!r.promoted && r.kind.canPromote && (inCamp r.side s || inCamp r.side target))
    else r.promoted || !deadRank r.side r.kind target) = true := by
  cases r with
  | mk colour kind promoted =>
    simp at side
    subst colour
    cases kind <;> cases promoted <;>
      simp [promoteHere,Kind.canPromote,inCamp,deadRank] <;> grind

theorem available (ctx : Faced p) (full : intact p.board) (clean : noAttackingMajor p.board)
    (cell : p.board.get s = some r) (us : r.side = .gote)
    (move : attacks p.board r s t = true) (other : s ≠ 0) (separate : s ≠ 9)
    (free : ¬ owns p.board t) : mobile p := by
  let pr := promoteHere r t
  have live := choose_promotion (s:=s) us t
  have safe := quiet_step_safe (r := {r with promoted := r.promoted || pr})
    full clean free other separate us
  have land :
      (!(p.board.get t).any (fun v => v.side == r.side || v.kind == .king)) = true := by
    cases target : p.board.get t with
    | none => rfl
    | some u =>
      have theirs : u.side = .sente := by
        cases e : u.side
        · rfl
        · exact False.elim (free ⟨u,target,e⟩)
      have notKing := not_enemy_king ctx cell us move target theirs
      simp [us,theirs,notKing]
  refine ⟨s,t,pr,?_⟩
  rw [←Option.isSome_iff_exists]
  unfold updated at safe
  rw [← us] at safe
  simp only [play?,slide?,cell,pr,live,land,move]
  simp [ctx.turn,pr,us] at safe ⊢
  exact safe

def controlSet : List Square := [0,1,2,3,9,10,11,12,18,19,20,21,27,28,29]

theorem controlled : controlSet.all (fun target =>
    target == 0 || guards.any (fun src => controls src target)) = true := by decide +kernel

theorem constrained (ctx : Faced p) (full : intact p.board) (clean : noAttackingMajor p.board)
    (stuck : ¬mobile p) (dest : t ∈ controlSet) : owns p.board t := by
  have act := List.all_eq_true.mp controlled t dest
  simp [List.any_eq_true] at act
  rcases act with rfl | ⟨source,here,step⟩
  · exact ⟨king,full.1.royal,rfl⟩
  obtain ⟨u,atSource,us,arm⟩ := full.1.held source (guard_letter here) (by simp)
  have ctl := controls_major step p.board us (arm here)
  apply Classical.byContradiction
  intro free
  exact stuck (available ctx full clean atSource us ctl (not_origin (guard_letter here))
    (guard_not_b here) free)

/-- No friendly geometrically available move can enter a nonfriendly square. -/
def Blocked (b : Board) :=
  ∀ s r t, b.get s = some r → r.side = .gote → attacks b r s t = true → owns b t

theorem blocked (ctx : Faced p) (full : intact p.board) (clean : noAttackingMajor p.board)
    (stuck : ¬mobile p) : Blocked p.board := by
  intro s r t cell us ctl
  apply Classical.byContradiction
  intro free
  obtain ⟨notKing,away⟩ := reserved full free
  by_cases root : s = 0
  · subst s
    rw [full.1.royal] at cell
    have := Option.some.inj cell
    subst r
    rw [factor] at ctl
    exact away (king_trapped t _ ctl)
  by_cases special : s = 9
  · subst s
    rw [full.2] at cell
    have := Option.some.inj cell
    subst r
    rw [factor] at ctl
    have := knight_target t _ ctl away notKing
    subst t
    exact free (constrained ctx full clean stuck (by decide))
  exact stuck (available ctx full clean cell us ctl root special free)

end

section
open Formations

def square (x y : Nat) : Square := ⟨x % 9 + 9*(y % 9),by omega⟩

theorem col_sq {x y : Nat} (hx : x < 9) : column (square x y) = x := by
  unfold square column
  simp [Nat.mod_eq_of_lt hx]

theorem row_sq {x y : Nat} (hy : y < 9) : rank (square x y) = y := by
  unfold square rank
  simp [Nat.mod_eq_of_lt hy]
  omega

def field (b : Board) (x y : Nat) (kind : Piece → Bool) : Bool :=
  (b.get (square x y)).any fun p => p.side == .gote && kind p

def filled (b : Board) (x y : Nat) : Bool := field b x y (fun _ => true)
def jumper (r : Piece) : Bool := !r.promoted && r.kind == .knight
def longMinor (r : Piece) : Bool := jumper r || (!r.promoted && r.kind == .lance)
def filePawn (r : Piece) : Bool := !r.promoted && r.kind == .pawn
def minor (r : Piece) : Bool := longMinor r || filePawn r
def diagonal (r : Piece) : Bool := !r.promoted && r.kind == .silver

def majorActive (r : Piece) := (r.kind = .rook ∨ r.kind = .bishop) → r.promoted = true

def reaches (r : Piece) (dx : Nat) (dy : Int) : Prop :=
  (jumper r = true ∧ dx = 1 ∧ dy = 2) ∨
  (jumper r = false ∧ dx = 0 ∧ dy = 1) ∨
  (minor r = false ∧ dx = 1 ∧ dy = 1) ∨
  (minor r = false ∧ diagonal r = true ∧ dx = 1 ∧ dy = -1) ∨
  (minor r = false ∧ diagonal r = false ∧
    ((dx = 1 ∧ dy = 0) ∨ (dx = 0 ∧ dy = -1)))

theorem simple_control {b : Board} {r : Piece} {s t : Square} (us : r.side = .gote)
    (majors : majorActive r)
    (reach : reaches r ((column t : Int) - column s).natAbs ((rank t : Int) - rank s)) :
    attacks b r s t = true := by
  have distinct : s ≠ t := by
    rintro rfl
    simp [reaches] at reach
  rw [factor]
  unfold attacksWith
  simp [distinct,us]
  have close : ((column t : Int) - column s).natAbs ≤ 1 ∧
      (((rank t : Int) - rank s).natAbs ≤ 1 ∨ jumper r = true) := by
    unfold reaches at reach
    grind
  have straight : jumper r = false → allows b s t = true := by
    intro notJumping
    have h := close.2.resolve_right (by simp [notJumping])
    unfold allows offsets
    have small : max ((column t : Int) - column s).natAbs
        ((rank t : Int) - rank s).natAbs - 1 = 0 := by omega
    simp [small]
  rcases r with ⟨colour,k,prom⟩
  cases k <;> cases prom <;>
    simp [reaches,minor,longMinor,jumper,filePawn,diagonal,majorActive] at reach majors close straight ⊢ <;>
    grind

structure MovementRules (b : Board) : Prop where
  promoted : ∀ s r, b.get s = some r → r.side = .gote → majorActive r
  active : ∀ s r, b.get s = some r → r.side = .gote →
    r.promoted = true ∨ deadRank .gote r.kind s = false

variable {b : Board} {x y i j : Nat} {r : Piece}

theorem at_iff : filled b x y = true ↔ owns b (square x y) := by
  simp [filled,field,owns,Option.any_eq_true]

theorem transfer (rules : MovementRules b) (block : Blocked b)
    (hx : x < 9) (hy : y < 9) (hi : i < 9) (hj : j < 9)
    (cell : b.get (square x y) = some r) (us : r.side = .gote)
    (motion : reaches r ((i : Int)-x).natAbs ((j : Int)-y)) : filled b i j = true := by
  rw [at_iff]
  apply block _ _ _ cell us
  apply simple_control us (rules.promoted _ _ cell us)
  simpa [col_sq hx,col_sq hi,row_sq hy,row_sq hj] using motion

theorem light_alive (rules : MovementRules b) (hy : y < 9)
    (cell : b.get (square x y) = some r) (us : r.side = .gote) (light : minor r = true) : y < 8 := by
  have h := rules.active _ _ cell us
  rcases r with ⟨_,k,prom⟩
  cases k <;> cases prom <;>
    simp [minor,longMinor,jumper,filePawn] at light <;>
    simp [deadRank,distanceToFarRank,row_sq hy] at h <;> omega

theorem knight_alive (rules : MovementRules b) (hy : y < 9)
    (cell : b.get (square x y) = some r) (us : r.side = .gote)
    (jump : jumper r = true) : y < 7 := by
  have h := rules.active _ _ cell us
  simp [jumper] at jump
  simp [jump.1,jump.2,deadRank,distanceToFarRank,row_sq hy] at h
  omega

end

end Shogi.Corner
