import Shogi.Formations.Corner.Free.Screen

namespace Shogi.Corner.Free
open Formations

/-- Outside the six sites, only membership of the first rank matters. -/
def zone (x : Square) : Square :=
  if x ∈ sites then x else if rank x = 0 then 2 else 20

def zones : List Square := [1,9,10,19,11,18,2,20]
theorem zone_ok : ∀ x, zone x ∈ zones ∧
    (∀ t ∈ sites, zone x = t ↔ x = t) ∧ (rank (zone x) = 0 ↔ rank x = 0) := by
  decide +kernel

def struck (f : Frame) (z : Square) (quiet : Bool) : Frame :=
  fun x => if x = z then (if x = 19 ∧ quiet then .calm else .target) else f x

def moved (f : Frame) (s t : Square) : Frame :=
  fun x => if x = t then f s else if x = s then .blank else f x

/-- Recapturing the arrival removes its new ray. The squares d and v
    are off the long diagonal from the corner. -/
def raysAfter (r : Rays) (z t : Square) (allowB : Bool) : Rays :=
  ⟨r.row || (z != t && rank z == 0),
   r.diagonal || (z != t && rank z != 0 && z != 19 && z != 18 && allowB)⟩

structure Facing (q : Position) (f : Frame) (r : Rays) (z : Square) (allowB : Bool) : Prop where
  context : Faced q
  fit : Fits q.board f
  rays : ∀ x p, q.board.get x = some p → p.side = .sente →
    (p.kind = .rook → rank x = 0 → r.row = true ∨ zone x = z) ∧
    (p.kind = .bishop → rank x ≠ 0 → x ≠ 19 → x ≠ 18 → r.diagonal = true ∨ (zone x = z ∧ allowB = true))

variable {p q : Position} {m : Move} {s t x z : Square} {f : Frame} {r : Rays}
  {quiet allowB : Bool}

theorem on_board (here : s ∈ sites) : s ≠ 0 := by simp [sites] at here; grind

theorem origin_or_same (tr : Trace p q m) (away : x ≠ landing m) :
    q.board.get x = none ∨ q.board.get x = p.board.get x := by
  have done := tr.done
  cases m with
  | drop k t =>
    simp only [landing] at away
    simp only [play?,drop?] at done
    split at done
    · injection done with eq
      subst q
      exact .inr (Vector.getElem_set_ne t.isLt x.isLt fun h => away (Fin.ext h.symm))
    contradiction
  | slide a t pr =>
    simp only [landing] at away
    simp only [play?,slide?] at done
    cases cell : p.board.get a with
    | none => simp [cell] at done
    | some u =>
      simp only [cell] at done
      obtain ⟨_,done⟩ := Option.ite_none_right_eq_some.mp done
      injection done with eq
      subst q
      change (updated p.board a t _).get x = none ∨ (updated p.board a t _).get x = _
      rw [updated_at]
      simp [away]
      grind

theorem cell_kept {mark : Mark} (tr : Trace p q m) (away : x ≠ landing m)
    (h : Cell p.board x mark) : Cell q.board x mark := by
  rcases origin_or_same tr away with empty|same
  · by_cases yes : mark.ours = true
    · obtain ⟨u,here,us⟩ := h.owned yes
      rw [tr.kept here us (.inl away)] at empty
      contradiction
    cases mark <;> simp [Mark.ours] at yes <;> simp [Cell,owns,empty]
  cases mark <;> simp [Cell,owns,same] at h ⊢ <;> exact h

theorem quiet_at_d (royal : q.board.get 0 = some king)
    (safe : checked q.board .gote ≠ true) : q.board.get 19 ≠ some jumper := by
  intro here
  apply safe
  unfold checked
  rw [king_at_origin _ royal]
  refine List.any_eq_true.mpr ⟨19,by simp [squares],?_⟩
  rw [here]
  rfl

theorem attacked (tr : Trace p q m) (before : Fits p.board f)
    (prior : limited p.board r)
    (calm : landing m = 19 → quiet = true → checked q.board .gote ≠ true)
    (bishop : allowB = false → ∀ x u, q.board.get x = some u → u.side = .sente → u.kind ≠ .bishop) :
    Facing q (struck f (zone (landing m)) quiet) r (zone (landing m)) allowB := by
  have root := tr.kept before.root rfl (.inr rfl)
  refine ⟨tr.context,⟨root,?_⟩,?_⟩
  · intro i hi
    unfold struck
    split
    next eq =>
      have landed := ((zone_ok _).2.1 i hi).mp eq.symm
      split
      next atD =>
        exact ⟨landed ▸ tr.unfriendly,atD.1.symm ▸ quiet_at_d root
          (calm (landed.trans atD.1) atD.2)⟩
      exact landed ▸ tr.unfriendly
    next apart =>
      exact cell_kept tr (fun h => apart (((zone_ok _).2.1 i hi).mpr h.symm).symm) (before.read i hi)
  intro i u here side
  by_cases on : i = landing m
  · refine ⟨fun _ _ => .inr (congrArg zone on),fun kind _ _ _ => .inr ⟨congrArg zone on,?_⟩⟩
    cases yes : allowB
    · exact (bishop yes i u here side kind).elim
    rfl
  rcases origin_or_same tr on with empty|same
  · rw [empty] at here
    contradiction
  have past := prior i u (same.symm.trans here) side
  exact ⟨fun k row => .inl (past.1 k row),fun k line away notV => .inl (past.2 k line away notV)⟩


def legalStep (f : Frame) (s t : Square) : Bool :=
  sites.contains s && sites.contains t && s != t && (f t).open &&
   (((f s == .guard || f s == .dragon) && controls s t) ||
    (f s == .knight && (offsets s t).isEmpty && attacksWith true knight s t) ||
    (f s == .dragon && f 10 == .blank && ((s == 1 && t == 19) || (s == 19 && t == 1))))

theorem reachable (h : Fits q.board f) (ok : legalStep f s t = true) :
    ∃ u, q.board.get s = some u ∧ u.side = .gote ∧ u.promoted = true ∧
      attacks q.board u s t = true := by
  simp [legalStep] at ok
  obtain ⟨⟨⟨⟨inside,_⟩,_⟩,_⟩,move⟩ := ok
  have source := h.read s inside
  rcases move with (step|jump)|long
  · obtain ⟨armed,control⟩ := step
    have guard : Cell q.board s .guard :=
      source.relax (by rcases armed with eq|eq <;> rw [eq] <;> decide)
    obtain ⟨u,here,us,role⟩ := guard
    exact ⟨u,here,us,role.2,controls_major control _ us role⟩
  · obtain ⟨⟨eq,noPath⟩,move⟩ := jump
    rw [eq] at source
    exact ⟨knight,source,rfl,rfl,by rw [factor]; simpa [allows,noPath] using move⟩
  obtain ⟨⟨eq,openAt⟩,direction⟩ := long
  rw [eq] at source
  refine ⟨Three.dragon,source,rfl,rfl,?_⟩
  have gap := h.read 10 (by decide)
  rw [openAt] at gap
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

theorem cell_transfer {b₁ b₂ : Board} {mark : Mark}
    (same : b₂.get t = b₁.get s) (present : Cell b₁ s mark) : Cell b₂ t mark := by
  cases mark <;> simp [Cell,owns,same] at present ⊢ <;> exact present

theorem shifts {u : Piece} (h : Fits q.board f)
    (fromSite : s ∈ sites) (toSite : t ∈ sites) (here : q.board.get s = some u) :
    Fits (updated q.board s t u) (moved f s t) := by
  constructor
  · simp [updated_at,Ne.symm (on_board fromSite),Ne.symm (on_board toSite),h.root]
  intro x inside
  unfold moved
  split
  · exact cell_transfer (by simp [updated_at, *]) (h.read s fromSite)
  split
  · simp_all [Cell,updated_at]
  exact cell_transfer (by simp [updated_at, *]) (h.read x inside)

theorem Facing.next {u : Piece} (h : Facing q f r z allowB)
    (us : u.side = .gote) (toSite : t ∈ sites) :
    limited (updated q.board s t u) (raysAfter r z t allowB) := by
  intro i y atI enemy
  rw [updated_at] at atI
  split at atI
  · simp at atI
    grind
  next other =>
    split at atI
    · contradiction
    have facts := h.rays i y atI enemy
    have apart : zone i ≠ t := fun eq => other (((zone_ok i).2.1 _ toSite).mp eq)
    constructor
    · intro k line
      rcases facts.1 k line with flag|same
      · simp [raysAfter,flag]
      rw [←same]
      simp [raysAfter,apart,(zone_ok i).2.2.mpr line]
    intro k line notD notV
    rcases facts.2 k line notD notV with flag|⟨same,permits⟩
    · simp [raysAfter,flag]
    have far : zone i ≠ 19 := fun eq => notD (((zone_ok i).2.1 19 (by decide)).mp eq)
    have offFile : zone i ≠ 18 := fun eq => notV (((zone_ok i).2.1 18 (by decide)).mp eq)
    have below : rank (zone i) ≠ 0 := fun eq => line ((zone_ok i).2.2.mp eq)
    rw [←same]
    simp [raysAfter,apart,far,offFile,below,permits]

abbrev Step := Square × Square

def verified (f : Frame) (r : Rays) (z : Square) (allowB : Bool) (a : Step) : Bool :=
  legalStep f a.1 a.2 && screen (moved f a.1 a.2) (raysAfter r z a.2 allowB)

theorem Facing.reply (h : Facing q f r z allowB) {a : Step}
    (ok : verified f r z allowB a = true) :
    ∃ v, play? q (.slide a.1 a.2 false) = some v ∧ v.turn = .sente ∧
      Fits v.board (moved f a.1 a.2) ∧ limited v.board (raysAfter r z a.2 allowB) := by
  obtain ⟨possible,safe⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨u,here,us,pr,control⟩ := reachable h.fit possible
  simp [legalStep] at possible
  obtain ⟨⟨⟨⟨src,dst⟩,_⟩,dest⟩,_⟩ := possible
  have changed := shifts h.fit src dst here
  have rays := h.next (s:=a.1) us dst
  obtain ⟨v,done,next,eq⟩ := take_step h.context here us pr control
    ((h.fit.read a.2 dst).available dest) (changed.secure rays safe)
  exact ⟨v,done,next,eq.symm ▸ changed,eq.symm ▸ rays⟩

end Shogi.Corner.Free
