import Shogi.Formations.Corner.Guards

/-!
Recapture or fill the old vacancy. The remaining case uses mobility of
the intact formation, discharged in Shogi.Formations.Corner.
-/

namespace Shogi.Corner
open Formations

variable {p q : Position} {m : Move} {hole : Option Square}

theorem recapture (tr : Trace p q m) (sh : Shape p.board hole) (old : noAttackingMajor p.board)
    (target : landing m ∈ letters) (present : hole ≠ some (landing m)) :
    ∃ s ∈ guards, ∃ v, play? q (.slide s (landing m) false) = some v ∧
      v.turn = .sente ∧ noAttackingMajor v.board ∧ (hole = none → Shape v.board (some s)) := by
  obtain ⟨s,arm,other,ne,step⟩ := has_guard sh.hole target present
  obtain ⟨r,cell,side,unit⟩ := sh.held s (guard_letter arm) other
  have source := tr.kept cell side (.inl ne)
  have control := controls_major step q.board side (unit arm)
  have before := capture_keeps_majors_off_board old tr.done (sh.guarded target present)
  let b := updated q.board s (landing m) r
  have clean : noAttackingMajor b := clean_update before side
  have gap : b.get s = none := by simp [b,updated_at,ne]
  have take : b.get (landing m) = some r := by simp [b,updated_at]
  have royal : b.get 0 = some king := by
    have kept := tr.kept sh.royal rfl (.inr rfl)
    simp [b,updated_at,Ne.symm (not_origin target),Ne.symm (not_origin (guard_letter arm)),kept]
  have occupied : ∀ x ∈ letters, hole ≠ some x → x ≠ s →
      ∃ u, b.get x = some u ∧ u.side = .gote ∧ (x ∈ guards → major u) := by
    intro x hx survives away
    by_cases atTarget : x = landing m
    · exact ⟨r,atTarget.symm ▸ take,side,fun _ => unit arm⟩
    obtain ⟨u,here,us,activeGuard⟩ := sh.held x hx survives
    have kept := tr.kept here us (.inl atTarget)
    exact ⟨u,by simp [b,updated_at,atTarget,away,kept],us,activeGuard⟩
  have barrier : owns b 9 := by
    have survives : hole ≠ some 9 := by
      intro atNine
      have := sh.hole
      simp [holes,guards,atNine] at this
    obtain ⟨u,here,us,_⟩ := occupied 9 (by decide) survives (Ne.symm (guard_not_b arm))
    exact ⟨u,here,us⟩
  have line : noEnemyOnLetters b := by
    intro x hx u atX
    by_cases isSource : x = s
    · simp [isSource,gap] at atX
    by_cases wasEmpty : hole = some x
    · have away : x ≠ landing m := by grind
      have remained := arrival_preserves_empty tr.done (sh.vacant x wasEmpty) away
      simp [b,updated_at,away,isSource,remained] at atX
    obtain ⟨v,here,us,_⟩ := occupied x hx wasEmpty isSource
    rw [atX] at here
    exact (Option.some.inj here).symm ▸ us
  have safe := safe_ordinary royal barrier clean line
  obtain ⟨v,played,next,eq⟩ := take_step tr.context source side (unit arm).2 control
    tr.unfriendly safe
  refine ⟨s,arm,v,played,next,eq.symm ▸ clean,?_⟩
  intro first
  rw [eq]
  refine ⟨royal,by simp [holes,arm],?_,?_⟩
  · intro x atX
    simp at atX
    exact atX ▸ gap
  · intro x hx valid
    exact occupied x hx (by simp [first]) (by grind)

theorem shield_intact :
    shield .gote 0 [0,1,9,10,19] [] = true := by decide +kernel

theorem shield_without_knight :
    shield .gote 0 [0,1,9,10] [19] = true := by decide +kernel

theorem safe_except_remote {b : Board} {s : Square}
    (royal : b.get 0 = some king)
    (only : s = 19 ∨ s = 11)
    (gap : b.get s = none)
    (rest : ∀ t ∈ letters, t ≠ s → owns b t) : checked b .gote = false := by
  have root : owns b 0 := ⟨king,royal,rfl⟩
  rcases only with rfl | rfl
  · apply safe shield_without_knight _ _ (king_at_origin _ royal)
    · intro t ht
      by_cases atKing : t = 0
      · exact atKing.symm ▸ root
      exact rest t (by simp [letters]; simp at ht; grind) (by simp at ht; grind)
    · simpa using gap
  · apply safe shield_intact _ (by simp) (king_at_origin _ royal)
    intro t ht
    by_cases atKing : t = 0
    · exact atKing.symm ▸ root
    exact rest t (by simp [letters]; simp at ht; grind) (by simp at ht; grind)

theorem distant_guard {t : Square} (member : t ∈ guards) :
    ∃ s ∈ guards, (s = 19 ∨ s = 11) ∧ s ≠ t ∧ controls s t = true := by
  simp [guards] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨11,by decide⟩
  · exact ⟨11,by decide⟩
  · exact ⟨11,by decide⟩
  · exact ⟨19,by decide⟩

theorem fill_hole {t : Square} (tr : Trace p q m) (sh : Shape p.board (some t))
    (away : landing m ∉ letters ∨ some t = some (landing m)) :
    ∃ s v, play? q (.slide s t false) = some v := by
  have member := sh.hole
  simp [holes] at member
  obtain ⟨s,arm,distant,ne,step⟩ := distant_guard member
  have existing := tr.unchanged sh away
  obtain ⟨r,cell,us,major⟩ := existing s (guard_letter arm) (by grind)
  have control := controls_major step q.board us (major arm)
  have empty : ¬ owns q.board t := by
    by_cases landed : t = landing m
    · rw [landed]
      exact tr.unfriendly
    have remained := arrival_preserves_empty tr.done (sh.vacant t rfl) landed
    simp [owns,remained]
  let b := updated q.board s t r
  have royal : b.get 0 = some king := by
    have kept := tr.kept sh.royal rfl (.inr rfl)
    simp [b,updated_at,Ne.symm (not_origin (guard_letter member)),
      Ne.symm (not_origin (guard_letter arm)),kept]
  have secured : checked b .gote = false := by
    apply safe_except_remote royal distant (by simp [b,updated_at,ne])
    intro x hx xne
    by_cases atT : x = t
    · exact ⟨r,by simp [b,updated_at,atT],us⟩
    obtain ⟨u,here,side,_⟩ := existing x hx (by grind)
    exact ⟨u,by simp [b,updated_at,atT,xne,here],side⟩
  obtain ⟨v,played,_⟩ := take_step tr.context cell us (major arm).2 control empty secured
  exact ⟨s,v,played⟩

def mobile (p : Position) : Prop :=
  ∃ s t pr v, play? p (.slide s t pr) = some v

theorem slide_facts {s t : Square} {pr : Bool} (turn : p.turn = .gote)
    (done : play? p (.slide s t pr) = some q) :
    ∃ r, p.board.get s = some r ∧ r.side = .gote ∧ attacks p.board r s t = true ∧
      (¬ owns p.board t) ∧ q.turn = .sente ∧
      q.board = updated p.board s t {r with promoted := r.promoted || pr} := by
  simp only [play?,slide?] at done
  cases source : p.board.get s with
  | none => simp [source] at done
  | some r =>
    simp only [source] at done
    obtain ⟨valid,done⟩ := Option.ite_none_right_eq_some.mp done
    simp only [Bool.and_eq_true,beq_iff_eq] at valid
    obtain ⟨⟨⟨⟨side,allowed⟩,_⟩,attack⟩,_⟩ := valid
    injection done with eq
    subst q
    refine ⟨r,rfl,side.trans turn,attack,?_,?_,rfl⟩
    · rintro ⟨u,cell,us⟩
      simp [cell,side,turn,us] at allowed
    · simp [side,turn,Side.other]

theorem reserved {b : Board} (full : intact b) {t : Square} (dest : ¬owns b t) :
    t ≠ 0 ∧ t ∉ letters := by
  constructor
  · rintro rfl
    exact dest ⟨king,full.1.royal,rfl⟩
  · exact fun h => dest (full.1.guarded h (by simp))

theorem king_trapped : ∀ t : Square, ∀ clear : Bool,
    attacksWith clear king 0 t = true → t ∈ letters := by decide +kernel

theorem knight_target : ∀ t : Square, ∀ clear : Bool,
    attacksWith clear knight 9 t = true → t ∉ letters → t ≠ 0 → t = 18 := by decide +kernel

theorem open_reply {b : Board} (full : intact b) (clean : noAttackingMajor b)
    {r : Piece} (us : r.side = .gote) : checked (updated b 10 18 r) .gote = false := by
  apply safe_ordinary
  · simpa [updated_at] using full.1.royal
  · obtain ⟨u,cell,side⟩ := full.1.barrier
    exact ⟨u,by simp [updated_at,cell],side⟩
  · exact clean_update clean us
  · intro x hx u cell
    rw [updated_at] at cell
    split at cell
    · simp at cell
      subst u
      exact us
    split at cell
    · contradiction
    exact full.1.line x hx u cell

theorem leaving_guard (ctx : Faced p) (full : intact p.board) (clean : noAttackingMajor p.board)
    (someMove : mobile p) :
    ∃ s t pr v, play? p (.slide s t pr) = some v ∧ s ≠ 0 ∧ s ≠ 9 := by
  obtain ⟨s,t,pr,v,done⟩ := someMove
  obtain ⟨r,cell,_,movement,away,_⟩ := slide_facts ctx.turn done
  have pos := reserved full away
  rw [factor] at movement
  by_cases root : s = 0
  · subst s
    rw [full.1.royal] at cell
    have := Option.some.inj cell
    subst r
    exact (pos.2 (king_trapped _ _ movement)).elim
  by_cases special : s = 9
  · subst s
    rw [full.2] at cell
    have := Option.some.inj cell
    subst r
    have step := knight_target t _ movement pos.2 pos.1
    subst t
    obtain ⟨u,here,us,arm⟩ := full.1.held 10 (by decide) (by decide)
    have type := arm (by decide)
    have ctl := controls_major (s:=10) (t:=18) (by decide) p.board us type
    obtain ⟨w,played,_⟩ := take_step ctx here us type.2 ctl away (open_reply full clean us)
    exact ⟨10,18,false,w,played,by decide⟩
  exact ⟨s,t,pr,v,done,root,special⟩

def prepared (b : Board) := intact b ∨ ∃ s, Shape b (some s)

theorem quiet (ctx : Faced p) (full : intact p.board) (clean : noAttackingMajor p.board)
    (someMove : mobile p) :
    ∃ s t pr v, play? p (.slide s t pr) = some v ∧ v.turn = .sente ∧
      noAttackingMajor v.board ∧ prepared v.board := by
  obtain ⟨s,t,pr,v,done,root,other⟩ := leaving_guard ctx full clean someMove
  obtain ⟨r,_,us,_,away,next,eq⟩ := slide_facts ctx.turn done
  obtain ⟨notKing,notLetter⟩ := reserved full away
  refine ⟨s,t,pr,v,done,next,?_,?_⟩
  · rw [eq]
    exact clean_update clean us
  have stayed : ∀ x ∈ letters, x ≠ s → v.board.get x = p.board.get x := by
    intro x hx valid
    have : x ≠ t := by grind
    simp [eq,updated_at,this,valid]
  have royal : v.board.get 0 = some king := by
    simp [eq,updated_at,Ne.symm root,Ne.symm notKing,full.1.royal]
  by_cases member : s ∈ letters
  · right
    have arm : s ∈ guards := by simp [letters] at member; simp [guards]; grind
    refine ⟨s,royal,by simp [holes,arm],?_,?_⟩
    · have apart : s ≠ t := by grind
      intro x coincide
      simp at coincide
      subst x
      simp [eq,updated_at,apart]
    · intro x hx separate
      rw [stayed x hx (by grind)]
      exact full.1.held x hx (by simp)
  · left
    have stable : ∀ x ∈ letters, v.board.get x = p.board.get x :=
      fun x hx => stayed x hx (by grind)
    refine ⟨⟨royal,full.1.hole,by simp,?_⟩,(stable 9 (by decide)).trans full.2⟩
    intro x hx separate
    rw [stable x hx]
    exact full.1.held x hx separate

/-- Conditions on a position after an enemy move. The intact case uses
    the material restrictions and the file-count argument. -/
def admissibleAfter (q : Position) :=
  ordinaryKings q.board ∧ (intact q.board → noAttackingMajor q.board ∧ mobile q)

theorem first_reply (turn : p.turn = .sente) (full : intact p.board)
    (clean : noAttackingMajor p.board) (move : play? p m = some q) (after : admissibleAfter q) :
    ∃ s t pr v, play? q (.slide s t pr) = some v ∧ v.turn = .sente ∧
      noAttackingMajor v.board ∧ prepared v.board := by
  have tr : Trace p q m := ⟨turn,move,after.1⟩
  by_cases landing : Formations.landing m ∈ letters
  · obtain ⟨s,_,v,played,next,small,shape⟩ := recapture tr full.1 clean landing (by simp)
    exact ⟨s,_,false,v,played,next,small,.inr ⟨s,shape rfl⟩⟩
  have kept := tr.remaining full landing
  obtain ⟨minor,action⟩ := after.2 kept
  exact quiet tr.context kept minor action

theorem second_reply (turn : p.turn = .sente) (ready : prepared p.board)
    (clean : noAttackingMajor p.board) (move : play? p m = some q) (after : admissibleAfter q) :
    mobile q := by
  have tr : Trace p q m := ⟨turn,move,after.1⟩
  rcases ready with full | ⟨s,sh⟩
  · by_cases target : landing m ∈ letters
    · obtain ⟨i,_,v,played,_⟩ := recapture tr full.1 clean target (by simp)
      exact ⟨i,_,false,v,played⟩
    exact (after.2 (tr.remaining full target)).2
  by_cases away : landing m ∉ letters ∨ some s = some (landing m)
  · obtain ⟨i,v,played⟩ := fill_hole tr sh away
    exact ⟨i,s,false,v,played⟩
  obtain ⟨i,_,v,played,_⟩ := recapture tr sh clean (by grind) (by grind)
  exact ⟨i,_,false,v,played⟩

/-- Choose the first reply before seeing the second attack. -/
theorem two_replies (turn : p.turn = .sente) (full : intact p.board)
    (clean : noAttackingMajor p.board) :
    checked p.board .gote = false ∧
    ∀ m q, play? p m = some q → admissibleAfter q →
      ∃ s t pr v, play? q (.slide s t pr) = some v ∧
        ∀ attack w, play? v attack = some w → admissibleAfter w → mobile w := by
  refine ⟨safe_ordinary full.1.royal full.1.barrier clean full.1.line,?_⟩
  intro m q played after
  obtain ⟨s,t,pr,v,used,next,minor,ready⟩ := first_reply turn full clean played after
  exact ⟨s,t,pr,v,used,fun _ _ => second_reply next ready minor⟩

end Shogi.Corner
