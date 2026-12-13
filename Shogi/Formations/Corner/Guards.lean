import Shogi.Formations.Recaptures

/-!
Control by promoted majors, the guard graph and the effect of an attack.
The five letters are the named squares in TwoReplies.md.
-/

namespace Shogi.Corner
open Formations

def letters : List Square := [1,9,10,19,11]
def guards : List Square := [1,10,19,11]
def holes : List (Option Square) := none :: guards.map some

def king : Piece := ⟨.gote,.king,false⟩
def knight : Piece := ⟨.gote,.knight,true⟩

def major (r : Piece) := (r.kind = .rook ∨ r.kind = .bishop) ∧ r.promoted = true

def noAttackingMajor (b : Board) := ∀ x r, b.get x = some r → r.side = .sente →
  r.kind ≠ .rook ∧ r.kind ≠ .bishop

def owns (b : Board) (x : Square) := ∃ r : Piece, b.get x = some r ∧ r.side = .gote

/-- A formation after at most one departure. The vacancy is known empty. -/
structure Shape (b : Board) (h : Option Square) : Prop where
  royal : b.get 0 = some king
  hole : h ∈ holes
  vacant : ∀ s, h = some s → b.get s = none
  held : ∀ s ∈ letters, h ≠ some s → ∃ r, b.get s = some r ∧ r.side = .gote ∧
    (s ∈ guards → major r)

def intact (b : Board) := Shape b none ∧ b.get 9 = some knight

theorem king_at_origin (b : Board) (h : b.get 0 = some king) : kingSquare b .gote = some 0 := by
  have first : squares = 0 :: squares.tail := by decide +kernel
  unfold kingSquare
  rw [first, List.find?_cons]
  simp [h, king]

def minorAttackTest :=
  squares.all fun a =>
    ([Kind.king,.gold,.silver,.knight,.lance,.pawn]).all fun k =>
    [false,true].all fun promoted =>
    [false,true].all fun path =>
      !attacksWith path ⟨.sente,k,promoted⟩ a 0 ||
      (path && !clearOn [9] a 0) || letters.contains a

set_option maxHeartbeats 3000000 in
theorem minor_attack_origins : minorAttackTest = true := by decide +kernel

theorem safe_ordinary {b : Board} (k : b.get 0 = some king) (barrier : owns b 9)
    (clean : noAttackingMajor b) (inner : ∀ s ∈ letters, ∀ r, b.get s = some r → r.side = .gote) :
    checked b .gote = false := by
  unfold checked
  rw [king_at_origin _ k]
  apply Bool.eq_false_iff.mpr
  intro danger
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp danger
  cases cell : b.get s with
  | none => simp [cell] at h
  | some r =>
    simp [cell] at h
    have side : r.side = .sente := by cases he : r.side <;> simp [he] at h ⊢
    have small := clean s r cell side
    have kinds : r.kind ∈ [Kind.king,.gold,.silver,.knight,.lance,.pawn] := by
      cases he : r.kind <;> simp [he] at small ⊢
    have occ : held b .gote [9] := by simpa [held,owns] using barrier
    have path := open_if s 0 occ
    have control := h.2
    rw [factor] at control
    have test := minor_attack_origins
    simp only [minorAttackTest,List.all_eq_true] at test
    have mark := test s hs r.kind kinds r.promoted (by cases r.promoted <;> simp)
      (allows b s 0) (by cases allows b s 0 <;> simp)
    have eq : Piece.mk .sente r.kind r.promoted = r := by cases r; simp_all
    simp [eq,control] at mark
    rcases mark with bad | on
    · have := path bad.1
      simp_all
    exact h.1 (inner s on r cell)

def controls (a t : Square) : Bool :=
  (offsets a t).isEmpty && attacksWith true ⟨.gote,.rook,true⟩ a t &&
    attacksWith true ⟨.gote,.bishop,true⟩ a t

theorem controls_major {s t : Square} (h : controls s t = true) (b : Board) {r : Piece}
    (side : r.side = .gote) (arm : major r) : attacks b r s t = true := by
  simp [controls] at h
  rw [factor]
  rcases r with ⟨us,k,prom⟩
  simp [major] at arm side
  obtain ⟨hK,rfl⟩ := arm
  rcases hK with rfl | rfl <;> simp [side,allows,h.1.1,h.1.2,h.2]

def graph :=
  holes.all fun h => letters.all fun t =>
    h == some t || guards.any fun s => h != some s && s != t && controls s t

theorem graph_ok : graph = true := by decide +kernel

theorem has_guard {h : Option Square} {t : Square} (whereHole : h ∈ holes)
    (target : t ∈ letters) (other : h ≠ some t) :
    ∃ s ∈ guards, h ≠ some s ∧ s ≠ t ∧ controls s t = true := by
  have ok := graph_ok
  simp only [graph,List.all_eq_true] at ok
  simpa [other,List.any_eq_true,and_assoc] using ok h whereHole t target

def updated (b : Board) (s t : Square) (r : Piece) :=
  (b.set s.val none s.isLt).set t.val (some r) t.isLt

theorem updated_at (b : Board) (s t x : Square) (r : Piece) :
    (updated b s t r).get x = if x = t then some r else if x = s then none else b.get x := by
  change (updated b s t r)[x.val] = if _ then _ else if _ then _ else b[x.val]
  simp [updated,Vector.getElem_set,Fin.ext_iff,eq_comm]

structure Faced (p : Position) : Prop where
  turn : p.turn = .gote
  kings : ordinaryKings p.board
  safe : checked p.board .sente = false

theorem not_enemy_king {p : Position} (ctx : Faced p) {s t : Square} {r u : Piece}
    (source : p.board.get s = some r) (friendly : r.side = .gote)
    (control : attacks p.board r s t = true)
    (target : p.board.get t = some u) (enemy : u.side = .sente) : u.kind ≠ .king := by
  intro isKing
  have found := ctx.kings t u target isKing
  rw [enemy] at found
  have danger : checked p.board .sente = true := by
    unfold checked
    rw [found]
    refine List.any_eq_true.mpr ⟨s,by simp [squares],?_⟩
    simp [source,friendly,control]
  simp [ctx.safe] at danger

theorem take_step {p : Position} (ctx : Faced p) {s t : Square} {r : Piece}
    (source : p.board.get s = some r) (friendly : r.side = .gote)
    (prom : r.promoted = true) (control : attacks p.board r s t = true)
    (landingFree : ¬ owns p.board t)
    (secured : checked (updated p.board s t r) .gote = false) :
    ∃ q, play? p (.slide s t false) = some q ∧ q.turn = .sente ∧
      q.board = updated p.board s t r := by
  unfold updated at secured
  have actual : (⟨.gote,r.kind,true⟩ : Piece) = r := by cases r; simp_all
  cases target : p.board.get t with
  | none =>
    simp [play?,slide?,ctx.turn,source,target,prom,control,friendly,Side.other,updated,actual,secured]
  | some u =>
    have theirs : u.side = .sente := by
      cases e : u.side
      · rfl
      · exact False.elim (landingFree ⟨u,target,e⟩)
    have notKing := not_enemy_king ctx source friendly control target theirs
    simp [play?,slide?,ctx.turn,source,target,prom,control,friendly,Side.other,updated,actual,
      secured,theirs,notKing]

theorem clean_update {b : Board} (before : noAttackingMajor b) {s t : Square} {r : Piece}
    (us : r.side = .gote) : noAttackingMajor (updated b s t r) := by
  intro x z cell side
  rw [updated_at] at cell
  split at cell
  · simp at cell
    grind
  split at cell
  · contradiction
  exact before x z cell side

theorem arrival_preserves_empty {p q : Position} {m : Move} {x : Square}
    (done : play? p m = some q) (old : p.board.get x = none)
    (apart : x ≠ landing m) : q.board.get x = none := by
  cases m with
  | slide s t pr =>
    simp only [play?,slide?] at done
    cases source : p.board.get s with
    | none => simp [source] at done
    | some r =>
      simp only [source] at done
      obtain ⟨_,done⟩ := Option.ite_none_right_eq_some.mp done
      injection done with eq
      subst q
      have after := updated_at p.board s t x { r with promoted := r.promoted || pr }
      simp only [landing] at apart
      simpa [apart,old,updated] using after
  | drop k t =>
    simp only [play?,drop?] at done
    split at done
    · injection done with eq
      subst q
      change (p.board.set t.val (some ⟨p.turn,k,false⟩) t.isLt).get x = none
      exact (Vector.getElem_set_ne t.isLt x.isLt
        (fun he => apart (Fin.ext he.symm))).trans old
    · contradiction

theorem capture_keeps_majors_off_board {p q : Position} {m : Move}
    (old : noAttackingMajor p.board) (done : play? p m = some q)
    (capture : owns p.board (landing m)) : noAttackingMajor q.board := by
  obtain ⟨u, occupied,_⟩ := capture
  cases m with
  | drop k t =>
    simp only [landing] at occupied
    simp [play?,drop?,occupied] at done
  | slide s t pr =>
    simp only [play?,slide?] at done
    cases source : p.board.get s with
    | none => simp [source] at done
    | some r =>
      simp only [source] at done
      obtain ⟨_,done⟩ := Option.ite_none_right_eq_some.mp done
      injection done with eq
      subst q
      intro a z cell side
      change (updated p.board s t {r with promoted := r.promoted || pr}).get a = some z at cell
      rw [updated_at] at cell
      split at cell
      · simp at cell
        subst z
        exact old s r source side
      split at cell
      · contradiction
      exact old a z cell side

def noEnemyOnLetters (b : Board) := ∀ s ∈ letters, ∀ r, b.get s = some r → r.side = .gote

theorem Shape.line {b : Board} {h : Option Square} (sh : Shape b h) : noEnemyOnLetters b := by
  intro s hs r cell
  by_cases gap : h = some s
  · have empty := sh.vacant s gap
    simp [empty] at cell
  obtain ⟨u,here,side,_⟩ := sh.held s hs gap
  rw [cell] at here
  exact (Option.some.inj here).symm ▸ side

theorem Shape.barrier {b : Board} {h : Option Square} (sh : Shape b h) : owns b 9 := by
  have keep : h ≠ some 9 := by
    intro eq
    have := sh.hole
    simp [holes,guards,eq] at this
  obtain ⟨u,here,side,_⟩ := sh.held 9 (by decide) keep
  exact ⟨u,here,side⟩

theorem Shape.guarded {b : Board} {h : Option Square} (sh : Shape b h)
    {s : Square} (letter : s ∈ letters) (covered : h ≠ some s) : owns b s := by
  obtain ⟨u,here,side,_⟩ := sh.held s letter covered
  exact ⟨u,here,side⟩

theorem guard_letter {s : Square} (hs : s ∈ guards) : s ∈ letters := by
  simp [guards] at hs
  simp [letters]
  grind

theorem guard_not_b {s : Square} (hs : s ∈ guards) : s ≠ 9 := by
  simp [guards] at hs
  grind

theorem not_origin {s : Square} (hs : s ∈ letters) : s ≠ 0 := by
  simp [letters] at hs
  grind

structure Trace (p q : Position) (m : Move) : Prop where
  turn : p.turn = .sente
  done : play? p m = some q
  normal : ordinaryKings q.board

variable {p q : Position} {m : Move} {hole : Option Square}

theorem Trace.context (tr : Trace p q m) : Faced q := by
  have move := preserves tr.done
  exact ⟨by rw [move.1,tr.turn]; rfl,tr.normal,by simpa [tr.turn] using move.2.1⟩

theorem Trace.kept (tr : Trace p q m) {s : Square} {r : Piece}
    (cell : p.board.get s = some r) (side : r.side = .gote)
    (guarded : s ≠ landing m ∨ r.kind = .king) : q.board.get s = some r := by
  exact (preserves tr.done).2.2.2 s r cell (by rw [tr.turn,side]; rfl) guarded

theorem Trace.unfriendly (tr : Trace p q m) : ¬ owns q.board (landing m) := by
  obtain ⟨u,here,side⟩ := (preserves tr.done).2.2.1
  rw [tr.turn] at side
  rintro ⟨v,there,friend⟩
  rw [here] at there
  have := Option.some.inj there
  grind

theorem Trace.unchanged (tr : Trace p q m) (sh : Shape p.board hole)
    (away : landing m ∉ letters ∨ hole = some (landing m)) :
    ∀ s ∈ letters, hole ≠ some s → ∃ r, q.board.get s = some r ∧ r.side = .gote ∧
      (s ∈ guards → major r) := by
  intro s h keep
  obtain ⟨r,cell,side,arm⟩ := sh.held s h keep
  have ne : s ≠ landing m := by grind
  exact ⟨r,tr.kept cell side (.inl ne),side,arm⟩

theorem Trace.remaining (tr : Trace p q m) (full : intact p.board)
    (away : landing m ∉ letters) : intact q.board := by
  have stayed := tr.kept full.1.royal rfl (.inr rfl)
  refine ⟨⟨stayed,full.1.hole,by simp,tr.unchanged full.1 (.inl away)⟩,
    tr.kept full.2 rfl (.inl ?_)⟩
  intro eq
  exact away (eq ▸ (by decide : (9 : Square) ∈ letters))

end Shogi.Corner
