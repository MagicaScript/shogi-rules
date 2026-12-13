import Shogi.Formations.Corner.Free.Contacts

/-! A first attack outside the five fixed sites preserves the shape.
A departure from e is used only when all three origins of an attack
on a will be friendly, removing the repeated-a exception. -/
namespace Shogi.Corner.Free
open Formations

variable {p q v : Position} {s t : Square} {m : Move} {pr : Bool}

theorem no_external_bishop (supply : Placement p.board) (full : intact p.board)
    (away : t ∉ letters) :
    ∀ u, p.board.get t = some u → u.kind ≠ .bishop := by
  intro u atT bishop
  have outside : t ∉ guards := fun on => away (guard_letter on)
  have excess : (t :: guards).length ≤ 4 := by
    apply supply.fewMajors _ (List.nodup_cons.mpr ⟨outside,by decide⟩)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|inside
    · exact ⟨u,atT,.inr bishop⟩
    obtain ⟨r,here,_,big⟩ := full.1.held x (guard_letter inside) (by simp)
    exact ⟨r,here,(big inside).1⟩
  simp [guards] at excess

def vacated (s : Square) : Three.Pattern := fun x => if x = s then none else Three.start x

theorem leaves (initial : Three.Match q.board Three.start) {u : Piece}
    (outside : t ∉ letters) (notK : t ≠ 0) (notRoot : s ≠ 0) (notB : s ≠ 9) :
    Three.Match (updated q.board s t u) (vacated s) := by
  refine ⟨?_,?_,?_⟩
  · simp [updated_at,Ne.symm notK,Ne.symm notRoot,initial.royal]
  · intro x hx
    have apart : x ≠ t := by grind
    simp [updated_at,apart,vacated,initial.cells x hx]
  · simp only [Three.clean,Bool.and_eq_true,List.all_eq_true]
    constructor
    · simp [vacated,Ne.symm notB]; rfl
    intro x hx
    unfold vacated
    split
    · rfl
    have clean := initial.friendly
    simp only [Three.clean,Bool.and_eq_true,List.all_eq_true] at clean
    exact clean.2 x hx

theorem intact_again (next : p.turn = .sente) (full : intact p.board)
    (clean : noAttackingMajor p.board) : twoLeft p := by
  intro m q done normal
  obtain ⟨s,t,pr,v,played,reply⟩ := (two_replies next full clean).2 m q done
    (after_attack next done normal)
  have turn : v.turn = .sente := by
    rw [(preserves played).1,(preserves done).1,next]
    rfl
  exact ⟨_,_,_,v,played,fun n w action norm => reply n w action (after_attack turn action norm)⟩

theorem after_departure (ctx : Faced q) (initial : Three.Match q.board Three.start)
    (old : noAttackingMajor q.board) (hand : noHandBishop q)
    (done : play? q (.slide s t pr) = some v) (notK : s ≠ 0) (notB : s ≠ 9)
    (choice : s ∉ letters ∨ s = 19 ∨ (s = 11 ∧
       ∀ i ∈ Three.origins 1, i = t ∨ owns q.board i)) : firstReply q := by
  obtain ⟨u,_,us,_,away,next,eq⟩ := slide_facts ctx.turn done
  obtain ⟨outsideK,outside⟩ := reserved initial.intact_start away
  have clean : noAttackingMajor v.board := by rw [eq]; exact clean_update old us
  have shape : Three.Match v.board (vacated s) := by
    rw [eq]
    exact leaves initial outside outsideK notK notB
  refine ⟨s,t,pr,v,done,?_⟩
  rcases choice with other|rfl|⟨rfl,held⟩
  · have same : Three.Match v.board Three.start := by
      refine ⟨shape.royal,?_,by decide⟩
      intro x hx
      have apart : x ≠ s := by grind
      simp [shape.cells x hx,vacated,apart]
    exact intact_again next same.intact_start clean
  · have setup : Fits v.board Branch.ordinary.frame := (read_pattern shape).relax (by decide +kernel)
    have empty := preserve_hand hand done (.inl (by rw [ctx.turn]; decide))
    exact use_table next setup clean (fun _ => empty) (by simp [exceptional])
  have closed : ∀ i ∈ Three.origins 1, owns v.board i := by
    intro i inside
    rcases held i inside with rfl|filled
    · exact ⟨{u with promoted:=u.promoted || pr},by rw [eq,updated_at];simp,us⟩
    by_cases target : i = t
    · exact (away (target ▸ filled)).elim
    have ne : i ≠ 11 := by simp [Three.origins] at inside; grind
    simpa [owns,eq,updated_at,target,ne] using filled
  have setup : Fits v.board Branch.departure.frame := by
    refine ⟨shape.royal,?_⟩
    intro x hx
    by_cases outer : x = 18
    · subst x
      exact closed 18 (by decide)
    have relax : (familiar (vacated 11) x).permits (Branch.departure.frame x) = true := by
      simp [sites] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
    exact ((read_pattern shape).read x hx).relax relax
  apply use_table next setup clean (by simp)
  intro n w tr rare
  simp [exceptional] at rare
  have hit := ((zone_ok _).2.1 _ (by decide : (1 : Square) ∈ sites)).mp rare
  obtain ⟨a,r,_,atA,them,reach,_⟩ := Three.capture_from tr
    (hit.symm ▸ shape.held (s:=1) (by decide) (by decide))
  have source := source_a (m:=n) clean shape.royal shape.line
    (shape.held (by decide) (by decide)) hit atA them reach
  obtain ⟨y,here,us⟩ := closed a source
  rw [here] at atA
  have same := Option.some.inj atA
  grind


theorem leave_step (ctx : Faced q) (initial : Three.Match q.board Three.start)
    (old : noAttackingMajor q.board) (hand : noHandBishop q)
    (free : ¬owns q.board t) (control : controls s t = true)
    (which : s = 19 ∨ (s = 11 ∧ ∀ i ∈ Three.origins 1, i = t ∨ owns q.board i)) :
    firstReply q := by
  have big : s ∈ guards := by simp [guards]; grind
  have notK := not_origin (guard_letter big)
  have notB := guard_not_b big
  have full := initial.intact_start
  obtain ⟨r,here,us,role⟩ := full.1.held s (guard_letter big) (by simp)
  obtain ⟨outsideK,outside⟩ := reserved full free
  have after := leaves (u:=r) initial outside outsideK notK notB
  have safe := safe_ordinary after.royal after.barrier (clean_update old us) after.line
  obtain ⟨v,done,_⟩ := take_step ctx here us (role big).2 (controls_major control _ us (role big))
    free safe
  exact after_departure ctx initial old hand done notK notB (.inr which)

def enclosed : List Square := [0,1,9,10,19,11,2,18,20]

def locked (r : Piece) (s : Square) : Bool :=
  squares.all fun t => [false,true].all fun path =>
    !attacksWith path r s t || (path && !clearOn enclosed s t) || enclosed.contains t

theorem locked_steps : locked Three.horse 1 = true ∧ locked Three.dragon 10 = true :=
  by decide +kernel

theorem blocked_exit (filled : held q.board .gote enclosed) {r : Piece}
    (test : locked r s = true) (hit : attacks q.board r s t = true) (away : ¬owns q.board t) :
    False := by
  simp only [locked,List.all_eq_true] at test
  have found := test t (by simp [squares]) (allows q.board s t) (by cases allows q.board s t <;> simp)
  rw [factor] at hit
  simp [hit] at found
  rcases found with block|on
  · exact Bool.false_ne_true (block.2.symm.trans (open_if _ _ filled block.1))
  exact away (filled t on)

theorem outside_reply (tr : Trace p q m) (initial : Three.Match p.board Three.start)
    (before : Placement p.board) (after : Placement q.board) (empty : noHandBishop p)
    (away : landing m ∉ letters) : firstReply q := by
  have same : Three.Match q.board Three.start :=
    ⟨tr.kept initial.royal rfl (.inr rfl),fun _ hi => initial.preserved tr hi (by grind),by decide⟩
  have hand := preserve_hand empty tr.done (.inr (no_external_bishop before initial.intact_start away))
  have intact := same.intact_start
  have clean := no_enemy_major after intact
  have ctx := tr.context
  by_cases v : owns q.board 18
  case neg => exact leave_step (s:=19) ctx same clean hand v (by decide) (.inl rfl)
  by_cases w : owns q.board 20
  case neg => exact leave_step (s:=19) ctx same clean hand w (by decide) (.inl rfl)
  by_cases u : owns q.board 2
  case neg =>
    refine leave_step (s:=11) ctx same clean hand u (by decide) (.inr ⟨rfl,?_⟩)
    intro i hi
    simp [Three.origins] at hi
    grind
  have fixed : held q.board .gote enclosed := by
    intro i hi
    by_cases member : i ∈ letters
    · exact intact.1.guarded member (by simp)
    have root : owns q.board 0 := ⟨_,same.royal,rfl⟩
    change owns q.board i
    simp [enclosed] at hi
    simp [letters] at member
    grind
  obtain ⟨s,t,pr,y,done,notK,notB⟩ :=
    leaving_guard ctx intact clean (intact_mobility ctx intact after)
  refine after_departure ctx same clean hand done notK notB ?_
  obtain ⟨r,here,_,hit,dest,_⟩ := slide_facts ctx.turn done
  by_cases outside : s ∈ letters
  case neg => exact .inl outside
  right
  simp [letters] at outside
  rcases outside with rfl|rfl|rfl|rfl|rfl
  · have horse : q.board.get 1 = some Three.horse := same.cells 1 (by decide)
    rw [horse] at here
    exact (blocked_exit fixed locked_steps.1 ((Option.some.inj here).symm ▸ hit) dest).elim
  · contradiction
  · have dragon : q.board.get 10 = some Three.dragon := same.cells 10 (by decide)
    rw [dragon] at here
    exact (blocked_exit fixed locked_steps.2 ((Option.some.inj here).symm ▸ hit) dest).elim
  · exact .inl rfl
  refine .inr ⟨rfl,?_⟩
  intro i hi
  simp [Three.origins] at hi
  grind

end Shogi.Corner.Free
