import Shogi.Formations.Corner.Checks.Lines

namespace Shogi.Corner.Three
open Formations

def origins (t : Square) : List Square :=
  if t == 1 then [2,18,20] else [36,38]

def sourceTest :=
  squares.all fun a =>
    ([Kind.king,.gold,.silver,.knight,.lance,.pawn]).all fun k =>
    [false,true].all fun promoted =>
    [false,true].all fun path =>
      !attacksWith path ⟨.sente,k,promoted⟩ a 1 ||
      (path && !clearOn [19] a 1) || a == 0 || letters.contains a || (origins 1).contains a

set_option maxHeartbeats 3000000 in
theorem source_geometry : sourceTest = true := by decide +kernel

variable {b : Board} {p q : Position} {m : Move} {f : Pattern}
  {s t : Square} {r : Piece}

theorem from_a_source (ordinary : noAttackingMajor b) (guarded : owns b 19)
    (outside : s ∉ letters) (apart : s ≠ 0) (here : b.get s = some r)
    (side : r.side = .sente) (attack : attacks b r s 1 = true) : s ∈ origins 1 := by
  have small := ordinary s r here side
  have kinds : r.kind ∈ [Kind.king,.gold,.silver,.knight,.lance,.pawn] := by
    cases he : r.kind <;> simp [he] at small ⊢
  have occ : held b .gote [19] := by simpa [held,owns] using guarded
  have path := open_if s 1 occ
  rw [factor] at attack
  have test := source_geometry
  simp only [sourceTest,List.all_eq_true] at test
  have mark := test s (by simp [squares]) r.kind kinds r.promoted (by cases r.promoted <;> simp)
    (allows b s 1) (by cases allows b s 1 <;> simp)
  have eq : Piece.mk .sente r.kind r.promoted = r := by cases r; simp_all
  simp [eq,attack,apart,outside] at mark
  rcases mark with bad | on
  · have := path bad.1
    simp_all
  exact on

theorem from_d_source : ∀ x : Square, ∀ path : Bool,
    attacksWith path ⟨.sente,.knight,false⟩ x 19 = true → x ∈ origins 19 :=
  by decide +kernel

theorem must_jump (side : r.side = .sente) (attack : attacks b r 19 0 = true) :
    r.kind = .knight ∧ r.promoted = false := by
  rw [factor] at attack
  rcases r with ⟨colour,k,prom⟩
  simp at side
  subst colour
  cases path : allows b 19 0 <;> cases k <;> cases prom <;> rw [path] at attack <;>
    revert attack <;> decide +kernel

theorem capture_from (tr : Trace p q m) (occupied : owns p.board (landing m)) :
    ∃ s r pr, p.board.get s = some r ∧ r.side = .sente ∧
    attacks p.board r s (landing m) = true ∧ q.board.get s = none ∧
    q.board.get (landing m) = some { r with promoted := r.promoted || pr } := by
  have done := tr.done
  obtain ⟨u,occupied,_⟩ := occupied
  cases m with
  | drop _ _ =>
    simp only [landing] at occupied
    simp [play?,drop?,occupied] at done
  | slide a t pr =>
    simp only [play?,slide?] at done
    cases source : p.board.get a with
    | none => simp [source] at done
    | some r =>
      simp only [source] at done
      obtain ⟨valid,done⟩ := Option.ite_none_right_eq_some.mp done
      simp only [Bool.and_eq_true,beq_iff_eq] at valid
      obtain ⟨⟨⟨⟨us,_⟩,_⟩,ctl⟩,_⟩ := valid
      have distinct : a ≠ t := by
        rintro rfl
        simp [attacks] at ctl
      injection done with eq
      subst q
      refine ⟨a,r,pr,source,us.trans tr.turn,ctl,?_,?_⟩
      · change (updated p.board a t {r with promoted := r.promoted || pr}).get a = none
        simp [updated_at,distinct]
      exact Vector.getElem_set_self t.isLt

theorem departure (h : Match p.board f) (tr : Trace p q m)
    (ordinary : noAttackingMajor p.board) (atT : landing m = t)
    (repeatAt : t ∈ repeated) (there : (f t).isSome = true)
    (stillD : (f 19).isSome = true) (check : t = 19 → checked q.board .gote = true) :
    ∃ s ∈ origins t, p.board.get s ≠ none ∧ q.board.get s = none := by
  have filled := h.held (contact_letter (repeated_contact repeatAt)) there
  obtain ⟨a,r,pr,source,us,attack,empty,arrived⟩ := capture_from tr (by simpa [atT] using filled)
  rw [atT] at attack arrived
  refine ⟨a,?_,by simp [source],empty⟩
  simp [repeated] at repeatAt
  rcases repeatAt with rfl | rfl
  · have outside : a ∉ letters := by
      intro hA
      have ally := h.line a hA r source
      grind
    have apart : a ≠ 0 := by
      intro eq
      rw [eq,h.royal] at source
      simp at source
      subst r
      contradiction
    exact from_a_source ordinary (h.held (by decide) stillD) outside apart source us attack
  obtain ⟨z,atZ,side,control⟩ := checker_after h tr ordinary (by rw [atT]; decide) (check rfl)
  rw [atT] at atZ control
  have facts := must_jump side control
  rw [arrived] at atZ
  simp at atZ
  subst z
  simp at facts
  have exactKnight : r = ⟨.sente,.knight,false⟩ := by cases r; simp_all
  rw [factor,exactKnight] at attack
  exact from_d_source _ _ attack

theorem king_at_a (empty : b.get 0 = none) (now : b.get 1 = some king) :
    kingSquare b .gote = some 1 := by
  have order : squares = 0 :: 1 :: squares.drop 2 := by decide +kernel
  unfold kingSquare
  rw [order,List.find?_cons,List.find?_cons]
  simp [empty,now,king]

theorem last_king_step (h : Match p.board (afterTwo 1 1)) (tr : Trace p q m)
    (ordinary : noAttackingMajor p.board) (atA : landing m = 1)
    (vacated : ∀ x ∈ origins 1, q.board.get x = none) : mobile q := by
  let b := updated q.board 0 1 king
  have empty : b.get 0 = none := by simp [b,updated_at]
  have arrived : b.get 1 = some king := by simp [b,updated_at]
  have ally : noEnemyOnLetters b := by
    intro x letter r here
    by_cases target : x = 1
    · subst x
      rw [arrived] at here
      have := Option.some.inj here
      subst r
      rfl
    have fixed := h.preserved tr letter (by grind)
    have notKing := not_origin letter
    simp [b,updated_at,target,notKing,fixed] at here
    exact h.friend letter here
  have d : owns b 19 := by
    have stayed := h.preserved tr (s:=19) (by decide) (by rw [atA]; decide)
    exact ⟨horse,by simp [b,updated_at,stayed];rfl,rfl⟩
  have clear : noAttackingMajor b := by
    have only := (only_new_major tr ordinary).preserved (r:=king) (s:=0) (t:=1) rfl
    intro x r cell foe
    by_cases eq : x = landing m
    · rw [eq,atA,arrived] at cell
      simp at cell
      subst r
      contradiction
    exact only x r eq cell foe
  have safe : checked b .gote = false := by
    unfold checked
    rw [king_at_a empty arrived]
    apply Bool.eq_false_iff.mpr
    intro danger
    obtain ⟨x,_,threat⟩ := List.any_eq_true.mp danger
    cases cell : b.get x with
    | none => simp [cell] at threat
    | some r =>
      simp [cell] at threat
      have side : r.side = .sente := by cases eq : r.side <;> simp [eq] at threat ⊢
      have away : x ≠ 0 := by intro eq; simp [eq,empty] at cell
      have outer : x ∉ letters := fun on => threat.1 (ally x on r cell)
      have src := from_a_source clear d outer away cell side threat.2
      have different : x ≠ 1 := by intro eq; simp [eq,letters] at outer
      simp [b,updated_at,away,different,vacated x src] at cell
  have atRoot := tr.kept h.royal rfl (.inr rfl)
  obtain ⟨u,atU,theirs⟩ := (preserves tr.done).2.2.1
  rw [atA] at atU
  rw [tr.turn] at theirs
  have ctl : attacks q.board king 0 1 = true := by
    rw [factor]
    cases allows q.board 0 1 <;> decide
  have nonKing := not_enemy_king tr.context atRoot rfl ctl atU theirs
  refine ⟨0,1,false,?_⟩
  rw [←Option.isSome_iff_exists]
  simp only [b,updated] at safe
  simp [play?,slide?,atRoot,atU,ctl,theirs,nonKing,tr.context.turn]
  exact ⟨by decide,safe⟩

/-- A third arrival on d can fail to give check. The horse can then
    step from a to c, keeping b closed against any lance. -/
theorem quiet_d (h : Match p.board (afterTwo 19 19)) (tr : Trace p q m)
    (ordinary : noAttackingMajor p.board) (atD : landing m = 19)
    (quiet : checked q.board .gote ≠ true) : mobile q := by
  let b := updated q.board 1 10 horse
  have source : q.board.get 1 = some horse := h.preserved tr (by decide) (by rw [atD]; decide)
  have gap : q.board.get 10 = none := h.preserved tr (by decide) (by rw [atD]; decide)
  have step : attacks q.board horse 1 10 = true :=
    controls_major (by decide) _ rfl (by simp [major,horse])
  have root := tr.kept h.royal rfl (.inr rfl)
  have royal : b.get 0 = some king := by simp [b,updated_at,root]
  have barrier : owns b 9 := by
    have held := h.preserved tr (s:=9) (by decide) (by rw [atD]; decide)
    exact ⟨knight,by simp [b,updated_at,held]; rfl,rfl⟩
  have only : onlyAt b 19 := by
    rw [←atD]
    exact (only_new_major tr ordinary).preserved (r:=horse) (s:=1) (t:=10) rfl
  have held : ∀ x ∈ letters, x ≠ 19 → ∀ r, b.get x = some r → r.side = .gote := by
    intro x on away r cell
    simp only [b,updated_at] at cell
    split at cell
    · simp at cell
      subst r
      rfl
    split at cell
    · contradiction
    rw [h.preserved tr on (by rw [atD]; exact away)] at cell
    exact h.friend on cell
  have safe : checked b .gote = false := by
    apply Bool.eq_false_iff.mpr
    intro check
    obtain ⟨r,atR,them,threat⟩ := checker royal barrier only held check
    obtain ⟨kind,prom⟩ := must_jump them threat
    have exactKnight : r = ⟨.sente,.knight,false⟩ := by cases r; simp_all
    simp [b,updated_at] at atR
    apply quiet
    unfold checked
    rw [king_at_origin _ root]
    refine List.any_eq_true.mpr ⟨19,by simp [squares],?_⟩
    rw [atR,exactKnight]
    rfl
  obtain ⟨v,done,_⟩ := take_step tr.context source rfl rfl step (by simp [owns,gap]) safe
  exact ⟨1,10,false,v,done⟩

end Shogi.Corner.Three
