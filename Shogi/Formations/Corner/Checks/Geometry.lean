import Shogi.Formations.Corner

/-!
Three checks in the home corner. The target names a,b,c,d,e in the
article are squares 1,9,10,19,11. The attacking player is Sente.
-/
namespace Shogi.Corner.Three
open Formations

def contacts : List Square := [1,9,10,19]
def repeated : List Square := [1,19]

def horse : Piece := ⟨.gote,.bishop,true⟩
def dragon : Piece := ⟨.gote,.rook,true⟩

abbrev Pattern := Square → Option Piece

def start : Pattern := fun x =>
  if x == 9 then some knight
  else if x == 1 || x == 19 then some horse
  else if x == 10 || x == 11 then some dragon
  else none

def shift (f : Pattern) (s t : Square) : Pattern :=
  fun x => if x = t then f s else if x = s then none else f x

def firstFrom (u : Square) : Square := if u == 1 || u == 19 then 11 else 19

def secondFrom (u v : Square) : Square :=
  if firstFrom u == 11 then (if v == 1 || v == 19 then 10 else 1)
  else (if v == 9 then 1 else 11)

def afterOne (u : Square) := shift start (firstFrom u) u
def afterTwo (u v : Square) := shift (afterOne u) (secondFrom u v) v

def clean (f : Pattern) : Bool :=
  (f 9).isSome && letters.all fun s => (f s).all fun r => r.side == .gote

def closed (f : Pattern) : Bool := clean f && (f 1).isSome && (f 10).isSome

structure Match (b : Board) (f : Pattern) : Prop where
  royal : b.get 0 = some king
  cells : ∀ s ∈ letters, b.get s = f s
  friendly : clean f = true

def straight (f : Pattern) (s t : Square) : Bool :=
  f s == some dragon && (f 10).isNone &&
    ((s == 1 && t == 19) || (s == 19 && t == 1))

def guard (f : Pattern) (s t : Square) : Bool :=
  guards.contains s && s != t &&
  (f s == some dragon || f s == some horse) &&
  (controls s t || straight f s t)

def finalGuard (f : Pattern) (t : Square) : Bool := guards.any fun s => guard f s t

def special (u v w : Square) : Bool := u == v && u == w && repeated.contains u

def strategy : Bool :=
  closed start && contacts.all fun u =>
    guard start (firstFrom u) u && closed (afterOne u) &&
    contacts.all fun v =>
      guard (afterOne u) (secondFrom u v) v && clean (afterTwo u v) &&
      letters.all fun w => special u v w || finalGuard (afterTwo u v) w

set_option maxHeartbeats 3000000 in
theorem strategy_ok : strategy = true := by decide +kernel

theorem first_step {u : Square} (atU : u ∈ contacts) :
    guard start (firstFrom u) u = true ∧ closed (afterOne u) = true := by
  have test := strategy_ok
  simp only [strategy,Bool.and_eq_true,List.all_eq_true] at test
  exact (test.2 u atU).1

theorem second_step {u v : Square} (atU : u ∈ contacts) (atV : v ∈ contacts) :
    guard (afterOne u) (secondFrom u v) v = true ∧ clean (afterTwo u v) = true := by
  have test := strategy_ok
  simp only [strategy,Bool.and_eq_true,List.all_eq_true] at test
  exact ((test.2 u atU).2 v atV).1

theorem third_step {u v w : Square}
    (atU : u ∈ contacts) (atV : v ∈ contacts) (atW : w ∈ letters)
    (other : ¬(u = v ∧ u = w ∧ u ∈ repeated)) :
    ∃ s, guard (afterTwo u v) s w = true := by
  have test := strategy_ok
  simp only [strategy,Bool.and_eq_true,List.all_eq_true] at test
  have result := ((test.2 u atU).2 v atV).2 w atW
  simp [special,finalGuard,other,and_assoc,List.any_eq_true] at result
  obtain ⟨s,_,ok⟩ := result
  exact ⟨s,ok⟩

variable {b : Board} {p q : Position} {m : Move} {f : Pattern} {s t : Square}

theorem contact_letter (present : t ∈ contacts) : t ∈ letters := by
  simp [contacts] at present
  simp [letters]
  grind

theorem repeated_contact (present : t ∈ repeated) : t ∈ contacts := by
  simp [repeated] at present
  simp [contacts]
  grind

theorem Match.friend (h : Match b f) (letter : s ∈ letters) {r : Piece}
    (piece : f s = some r) : r.side = .gote := by
  have value := h.friendly
  simp only [clean,Bool.and_eq_true,List.all_eq_true] at value
  simpa [piece] using value.2 s letter

theorem Match.held (h : Match b f) (letter : s ∈ letters)
    (there : (f s).isSome = true) : owns b s := by
  obtain ⟨r,cell⟩ := Option.isSome_iff_exists.mp there
  exact ⟨r,(h.cells s letter).trans cell,h.friend letter cell⟩

theorem Match.preserved (h : Match p.board f) (tr : Trace p q m)
    (letter : s ∈ letters) (away : s ≠ landing m) : q.board.get s = f s := by
  have eq := h.cells s letter
  cases occ : f s with
  | none => exact arrival_preserves_empty tr.done (eq.trans occ) away
  | some r => exact tr.kept (eq.trans occ) (h.friend letter occ) (.inl away)

theorem ready (original : Match p.board f) (tr : Trace p q m)
    (active : guard f s t = true)
    (move : landing m = t ∨ landing m ∉ letters) :
    ∃ r, q.board.get s = some r ∧ r.side = .gote ∧ major r ∧ attacks q.board r s t = true := by
  simp [guard] at active
  obtain ⟨⟨⟨inside,notDest⟩,identity⟩,reach⟩ := active
  have preserved := original.preserved tr (guard_letter inside) (by
    have := guard_letter inside
    grind)
  have role : ∃ r, f s = some r ∧ r.side = .gote ∧ major r := by
    rcases identity with d | h
    · exact ⟨dragon,d,rfl,by simp [major,dragon]⟩
    exact ⟨horse,h,rfl,by simp [major,horse]⟩
  obtain ⟨r,atS,us,arm⟩ := role
  refine ⟨r,preserved.trans atS,us,arm,?_⟩
  rcases reach with localStep | ray
  · exact controls_major localStep _ us arm
  simp [straight,atS] at ray
  obtain ⟨⟨rfl,empty⟩,direction⟩ := ray
  have gap : q.board.get 10 = none :=
    (original.preserved tr (by decide) (by
      have : (10 : Square) ∈ letters := by decide
      grind)).trans empty
  have clear : q.board.getD 10 none = none := by
    change q.board[10] = none at gap
    simp [Vector.getD,gap]
  rw [factor]
  rcases direction with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have opened : allows q.board 1 19 = true := by
      change ((q.board.getD 10 none).isNone && true) = true
      simp [clear]
    rw [opened]
    decide
  · have opened : allows q.board 19 1 = true := by
      change ((q.board.getD 10 none).isNone && true) = true
      simp [clear]
    rw [opened]
    decide

theorem Match.barrier (h : Match b f) : owns b 9 := by
  have ok := h.friendly
  simp only [clean,Bool.and_eq_true] at ok
  exact h.held (by decide) ok.1

theorem Match.line (h : Match b f) : noEnemyOnLetters b := by
  intro x on r cell
  exact h.friend on ((h.cells x on).symm.trans cell)

theorem safe_when (h : Match p.board f) (cover : closed f = true)
    (root : b.get 0 = some king) (same : ∀ s ∈ contacts, b.get s = f s) :
    checked b .gote = false := by
  simp only [closed,Bool.and_eq_true] at cover
  have hold : ∀ x ∈ contacts, (f x).isSome = true → owns b x := by
    intro x hx present
    obtain ⟨r,atX⟩ := Option.isSome_iff_exists.mp present
    exact ⟨r,(same x hx).trans atX,h.friend (contact_letter hx) atX⟩
  have fixed : held b .gote [0,1,9,10] := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨king,root,rfl⟩
    · exact hold 1 (by decide) cover.1.2
    · have ok := h.friendly
      simp only [clean,Bool.and_eq_true] at ok
      exact hold 9 (by decide) ok.1
    exact hold 10 (by decide) cover.2
  cases d : f 19 with
  | none =>
    exact safe shield_without_knight fixed
      (by simpa using (same 19 (by decide)).trans d) (king_at_origin b root)
  | some r =>
    apply safe shield_intact _ (by simp) (king_at_origin b root)
    intro x hx
    by_cases slot : x = 19
    · subst x
      exact hold 19 (by decide) (by simp [d])
    exact fixed x (by simp at hx ⊢;grind)

theorem direct (h : Match p.board f) (tr : Trace p q m) (cover : closed f = true)
    (check : checked q.board .gote = true) : landing m ∈ contacts := by
  apply Classical.byContradiction
  intro other
  have root := tr.kept h.royal rfl (.inr rfl)
  have preserve : ∀ s ∈ contacts, q.board.get s = f s :=
    fun _ hs => h.preserved tr (contact_letter hs) (by grind)
  simp [safe_when h cover root preserve] at check

def onlyAt (b : Board) (d : Square) :=
  ∀ x r, x ≠ d → b.get x = some r → r.side = .sente → r.kind ≠ .rook ∧ r.kind ≠ .bishop

theorem only_new_major (tr : Trace p q m) (old : noAttackingMajor p.board) :
    onlyAt q.board (landing m) := by
  intro x r other atX enemy
  have done := tr.done
  cases m with
  | drop k t =>
    simp only [landing] at other
    simp only [play?,drop?] at done
    split at done
    · injection done with eq
      subst q
      have eq : (p.board.set t.val (some ⟨p.turn,k,false⟩) t.isLt).get x = p.board.get x := by
        exact Vector.getElem_set_ne t.isLt x.isLt (fun h => other (Fin.ext h.symm))
      exact old x r (eq.symm.trans atX) enemy
    contradiction
  | slide s t pr =>
    simp only [landing] at other
    simp only [play?,slide?] at done
    cases cell : p.board.get s with
    | none => simp [cell] at done
    | some u =>
      simp only [cell] at done
      obtain ⟨_,done⟩ := Option.ite_none_right_eq_some.mp done
      injection done with eq
      subst q
      change (updated p.board s t {u with promoted := u.promoted || pr}).get x = some r at atX
      rw [updated_at] at atX
      simp only [other,ite_false] at atX
      split at atX
      · contradiction
      exact old x r atX enemy

theorem guard_facts (step : guard f s t = true) :
    s ∈ guards ∧ s ≠ t ∧ (f s).isSome = true := by
  simp [guard] at step
  obtain ⟨⟨⟨armed,distinct⟩,form⟩,_⟩ := step
  refine ⟨armed,distinct,?_⟩
  rcases form with eq|eq <;> simp [eq]

theorem clean_shift (before : clean f = true) (active : guard f s t = true) :
    clean (shift f s t) = true := by
  obtain ⟨arm,_,occupied⟩ := guard_facts active
  have notB := guard_not_b arm
  simp only [clean,Bool.and_eq_true,List.all_eq_true] at before ⊢
  constructor
  · by_cases atB : 9 = t
    · simp [shift,atB,occupied]
    simp [shift,atB,Ne.symm notB,before.1]
  intro x hx
  unfold shift
  split
  · exact before.2 s (guard_letter arm)
  split
  · rfl
  exact before.2 x hx

theorem moved_pattern (h : Match p.board f) (tr : Trace p q m)
    (on : t ∈ letters) (move : landing m = t ∨ landing m ∉ letters)
    (active : guard f s t = true) {r : Piece} (source : q.board.get s = some r) :
    Match (updated q.board s t r) (shift f s t) := by
  obtain ⟨arm,ne,_⟩ := guard_facts active
  have src := guard_letter arm
  have dest := on
  have root := tr.kept h.royal rfl (.inr rfl)
  refine ⟨?_,?_,clean_shift h.friendly active⟩
  · simp [updated_at,Ne.symm (not_origin src),Ne.symm (not_origin dest),root]
  intro x hx
  rw [updated_at]
  unfold shift
  split
  · exact source.symm.trans (h.preserved tr src (by grind))
  split
  · rfl
  exact h.preserved tr hx (by grind)

theorem onlyAt.preserved {z : Square} (old : onlyAt b z) {r : Piece} (us : r.side = .gote) :
    onlyAt (updated b s t r) z := by
  intro x u ne atX foe
  rw [updated_at] at atX
  split at atX
  · simp at atX
    grind
  split at atX
  · contradiction
  exact old _ _ ne atX foe

theorem restore (h : Match p.board f) (tr : Trace p q m) (ordinary : noAttackingMajor p.board)
    (on : landing m ∈ letters) (active : guard f s (landing m) = true) :
    ∃ v, play? q (.slide s (landing m) false) = some v ∧ v.turn = .sente ∧
      Match v.board (shift f s (landing m)) ∧ noAttackingMajor v.board := by
  obtain ⟨r,atS,us,major,ctl⟩ := ready h tr active (.inl rfl)
  have fixed := moved_pattern h tr on (.inl rfl) active atS
  have before := (only_new_major tr ordinary).preserved (s:=s) (t:=landing m) us
  have clean : noAttackingMajor (updated q.board s (landing m) r) := by
    intro x u cell side
    by_cases landed : x = landing m
    · subst x
      simp [updated_at] at cell
      grind
    exact before _ _ landed cell side
  have cleared := safe_ordinary fixed.royal fixed.barrier clean fixed.line
  obtain ⟨v,done,next,eq⟩ := take_step tr.context atS us major.2 ctl tr.unfriendly cleared
  exact ⟨v,done,next,eq.symm ▸ fixed,eq.symm ▸ clean⟩

end Shogi.Corner.Three
