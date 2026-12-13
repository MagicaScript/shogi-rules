import Shogi.Formations.Corner.Free.Operational

/-! Responses to attacks landing on a,b,c,d,e. Two successive captures
on a necessarily check. The earlier checking strategy handles that case
and two checks on d. A quiet capture on d can instead be met by moving
the promoted knight onto v, one square farther along the file. -/
namespace Shogi.Corner.Free
open Formations

variable {p q v w : Position} {m n : Move} {x : Square} {f : Three.Pattern}

def describe (u : Option Piece) : Mark :=
  if u == none then .blank else if u == some Three.dragon then .dragon
  else if u == some Three.horse then .guard else if u == some knight then .knight else .any

def familiar (f : Three.Pattern) (x : Square) : Mark :=
  if x ∈ letters then describe (f x) else .any

theorem read_pattern (h : Three.Match p.board f) : Fits p.board (familiar f) := by
  refine ⟨h.royal,?_⟩
  intro i _
  unfold familiar
  split
  next inside =>
    have cell := h.cells i inside
    unfold describe
    split
    · simp_all [Cell]
    split
    · simp_all [Cell]
    split
    · exact ⟨Three.horse,by grind,rfl,by simp [major,Three.horse]⟩
    split
    · simp_all [Cell]
    trivial
  trivial

def activeA : Bool :=
  (Three.origins 1).all fun s =>
    ([Kind.king,.gold,.silver,.knight,.lance,.pawn]).all fun k =>
    [false,true].all fun prom => [false,true].all fun pr =>
    [false,true].all fun path =>
      !attacksWith path ⟨.sente,k,prom⟩ s 1 ||
      (!(prom || pr) && deadRank .sente k 1) ||
      attacksWith true ⟨.sente,k,prom || pr⟩ 1 0

theorem active_at_a : activeA = true := by decide +kernel

theorem source_a (old : noAttackingMajor p.board)
    (royal : p.board.get 0 = some king) (line : noEnemyOnLetters p.board)
    (occupied : owns p.board 19) (atA : landing m = 1) {u : Piece}
    (here : p.board.get x = some u) (side : u.side = .sente)
    (step : attacks p.board u x (landing m) = true) : x ∈ Three.origins 1 := by
  have outside : x ∉ letters := by intro on; have := line _ on _ here; grind
  have apart : x ≠ 0 := by
    rintro rfl
    rw [royal] at here
    simp at here
    subst u
    contradiction
  rw [atA] at step
  exact Three.from_a_source old occupied outside apart here side step

theorem gives_a_check (tr : Trace p q m) (old : noAttackingMajor p.board)
    (h : Three.Match p.board f) (atA : landing m = 1)
    (ownsA : (f 1).isSome = true) (ownsD : (f 19).isSome = true) :
    checked q.board .gote = true := by
  have done := tr.done
  have root := tr.kept h.royal rfl (.inr rfl)
  cases m with
  | drop k s =>
    obtain ⟨u,here,_⟩ := h.held (s:=1) (by decide) ownsA
    change s = 1 at atA
    simp [play?,drop?,atA,here] at done
  | slide a t pr =>
    change t = 1 at atA
    subst t
    simp only [play?,slide?] at done
    cases source : p.board.get a with
    | none => simp [source] at done
    | some u =>
      simp only [source] at done
      obtain ⟨valid,done⟩ := Option.ite_none_right_eq_some.mp done
      simp only [Bool.and_eq_true,beq_iff_eq] at valid
      obtain ⟨⟨⟨⟨turn,_⟩,live⟩,step⟩,_⟩ := valid
      have enemy := turn.trans tr.turn
      have origin := source_a (m:=.slide a 1 pr) old h.royal h.line (h.held (by decide) ownsD) rfl source enemy step
      have unit := old _ _ source enemy
      have kinds : u.kind ∈ [Kind.king,.gold,.silver,.knight,.lance,.pawn] := by
        cases e : u.kind <;> simp [e] at unit ⊢
      have all := active_at_a
      simp only [activeA,List.all_eq_true] at all
      have one := all _ origin _ kinds u.promoted (by cases u.promoted <;> simp)
        pr (by cases pr <;> simp) (allows p.board a 1) (by cases allows p.board a 1 <;> simp)
      have same : Piece.mk .sente u.kind u.promoted = u := by cases u; simp_all
      rw [factor] at step
      simp [same,step] at one
      have check : attacksWith true ⟨.sente,u.kind,u.promoted || pr⟩ 1 0 = true := by
        rcases one with dead|attack
        · simp [enemy,dead.1.1,dead.1.2,dead.2] at live
        exact attack
      unfold checked
      rw [king_at_origin _ root]
      refine List.any_eq_true.mpr ⟨1,by simp [squares],?_⟩
      injection done with eq
      have placed : q.board.get 1 = some {u with promoted := u.promoted || pr} := by
        rw [←eq]
        exact Vector.getElem_set_self (show 1 < 81 by decide)
      rw [placed]
      simp [enemy]
      exact check


def firstReply (q : Position) :=
  ∃ s t pr v, play? q (.slide s t pr) = some v ∧ twoLeft v

theorem checking_pair (tr : Trace p q m) (initial : Three.Match p.board Three.start)
    (old : noAttackingMajor p.board) (check : checked q.board .gote = true)
    (reply : play? q (.slide (Three.firstFrom (landing m)) (landing m) false) = some v)
    (later : Trace v w n) (also : checked w.board .gote = true) : finalReply w := by
  have paired := (Three.two_checks_then_any tr.turn initial old).2 m q tr.done tr.normal check
  obtain ⟨p₁,first,next⟩ := paired
  have same := Option.some.inj (first.symm.trans reply)
  subst p₁
  obtain ⟨p₂,second,last⟩ := next n w later.done later.normal also
  exact ⟨_,_,false,p₂,second,fun m₂ q₂ done norm => last m₂ q₂ done norm.kings⟩

theorem ordinary_path (tr : Trace p q m) (initial : Three.Match p.board Three.start)
    (old : noAttackingMajor p.board) (empty : noHandBishop p)
    (on : landing m ∈ ([9,10,11] : List Square)) : firstReply q := by
  have noB : ∀ u, p.board.get (landing m) = some u → u.kind ≠ .bishop := by
    intro u atU
    rw [initial.cells _ (by simp [letters]; simp at on; grind)] at atU
    simp [Three.start,Three.dragon,knight] at atU
    simp at on
    rcases on with hit|hit|hit <;> simp [hit] at atU <;> subst u <;> decide
  have move : Three.guard Three.start (Three.firstFrom (landing m)) (landing m) = true := by
    simp at on
    rcases on with hit|hit|hit <;> rw [hit] <;> decide
  have inside : landing m ∈ letters := by simp [letters]; simp at on; grind
  obtain ⟨v,done,next,shape,clean⟩ := Three.restore initial tr old inside move
  have smaller : refines (familiar (Three.afterOne (landing m))) Branch.ordinary.frame = true := by
    simp at on
    rcases on with hit|hit|hit <;> rw [hit] <;> decide +kernel
  have hand := preserve_hand (preserve_hand empty tr.done (.inr noB)) done
    (.inl (by rw [tr.context.turn]; decide))
  exact ⟨_,_,false,v,done,use_table next ((read_pattern shape).relax smaller)
    clean (fun _ => hand) (by simp [exceptional])⟩

theorem at_first_a (tr : Trace p q m) (initial : Three.Match p.board Three.start)
    (old : noAttackingMajor p.board) (hit : landing m = 1) : firstReply q := by
  have on : landing m ∈ Three.contacts := by rw [hit]; decide
  obtain ⟨v,done,next,shape,clean⟩ :=
    Three.restore initial tr old (Three.contact_letter on) (Three.first_step on).1
  have check := gives_a_check tr old initial hit (by decide) (by decide)
  have action := done
  rw [hit] at done shape
  have fit : Fits v.board Branch.firstA.frame := (read_pattern shape).relax (by decide +kernel)
  refine ⟨_,_,false,v,done,use_table next fit clean (by simp) ?_⟩
  intro n w later rare
  simp [exceptional] at rare
  have land := ((zone_ok _).2.1 _ (by decide : (1 : Square) ∈ sites)).mp rare
  have also := gives_a_check later clean shape land (by decide) (by decide)
  exact checking_pair tr initial old check action later also

theorem at_first_d (tr : Trace p q m) (initial : Three.Match p.board Three.start)
    (old : noAttackingMajor p.board) (hit : landing m = 19)
    (regular : checked q.board .gote = true ∨ owns q.board 18) : firstReply q := by
  have on : landing m ∈ Three.contacts := by rw [hit]; decide
  obtain ⟨v,done,next,shape,clean⟩ :=
    Three.restore initial tr old (Three.contact_letter on) (Three.first_step on).1
  have action := done
  rw [hit] at done shape
  have fit : Fits v.board Branch.firstD.frame := (read_pattern shape).relax (by decide +kernel)
  refine ⟨_,_,false,v,done,?_⟩
  rcases regular with check|held
  · apply use_table next fit clean (by simp)
    intro n w later rare
    simp [exceptional,quietMove] at rare
    exact checking_pair tr initial old check action later rare.2
  have keep : owns v.board 18 := by
    obtain ⟨u,_,_,_,_,_,eq⟩ := slide_facts tr.context.turn done
    simpa [eq,owns,updated_at,Three.firstFrom] using held
  have strong : Fits v.board Branch.protectedD.frame := by
    refine ⟨fit.root,?_⟩
    intro i hi
    by_cases special : i = 18
    · exact special.symm ▸ (show Cell v.board 18 (Branch.protectedD.frame 18) from keep)
    have same : Branch.protectedD.frame i = Branch.firstD.frame i := by
      simp [Branch.frame,grid,special]
    rw [same]
    exact fit.read i hi
  exact use_table next strong clean (by simp) (by simp [exceptional])


theorem no_landing {u : Piece} (later : Trace v w n)
    (present : v.board.get (landing n) = some u) (enemy : u.side = .sente) : False := by
  have done := later.done
  cases n with
  | drop k t =>
    simp only [landing] at present
    simp [play?,drop?,present] at done
  | slide a t pr =>
    simp only [landing] at present
    cases src : v.board.get a with
    | none => simp [play?,slide?,src] at done
    | some y =>
      simp only [play?,slide?,src] at done
      obtain ⟨valid,_⟩ := Option.ite_none_right_eq_some.mp done
      simp only [Bool.and_eq_true,beq_iff_eq] at valid
      have same := valid.1.1.1.1.trans later.turn
      simp [present,enemy,same] at valid

theorem advance_knight (tr : Trace p q m) (initial : Three.Match p.board Three.start)
    (old : noAttackingMajor p.board) (hit : landing m = 19)
    (quiet : checked q.board .gote ≠ true) (free : ¬owns q.board 18) : firstReply q := by
  have existsD := initial.held (s:=19) (by decide) (by decide)
  have clean := capture_keeps_majors_off_board old tr.done (hit.symm ▸ existsD)
  let frame := grid .guard .knight .dragon .calm .dragon .target
  have root := tr.kept initial.royal rfl (.inr rfl)
  have fit : Fits q.board frame := by
    refine ⟨root,?_⟩
    intro i inside
    simp [sites] at inside
    rcases inside with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨Three.horse,initial.preserved tr (by decide) (by rw [hit]; decide),
        rfl,by simp [major,Three.horse]⟩
    · exact initial.preserved tr (by decide) (by rw [hit]; decide)
    · exact initial.preserved tr (by decide) (by rw [hit]; decide)
    · exact ⟨hit ▸ tr.unfriendly,quiet_at_d root quiet⟩
    · exact initial.preserved tr (by decide) (by rw [hit]; decide)
    · exact free
  have facing : Facing q frame noRays 19 true := by
    refine ⟨tr.context,fit,?_⟩
    intro x u here them
    have small := clean x u here them
    exact ⟨fun k => (small.1 k).elim,fun k => (small.2 k).elim⟩
  obtain ⟨v,done,next,shape,_⟩ := facing.reply (a:=(9,18)) (by decide +kernel)
  have branch : Fits v.board Branch.advanced.frame := shape.relax (by decide +kernel)
  obtain ⟨u,atD,theirs⟩ := (preserves tr.done).2.2.1
  rw [hit] at atD
  obtain ⟨y,_,us,_,_,_,eq⟩ := slide_facts tr.context.turn done
  have kept : v.board.get 19 = some u := by simp [eq,updated_at,atD]
  have small : noAttackingMajor v.board := by rw [eq]; exact clean_update clean us
  refine ⟨9,18,false,v,done,use_table next branch small (by simp) ?_⟩
  intro n w later impossible
  simp [exceptional] at impossible
  rw [←((zone_ok _).2.1 _ (by decide : (19 : Square) ∈ sites)).mp impossible] at kept
  exact (no_landing later kept (theirs.trans tr.turn)).elim

end Shogi.Corner.Free
