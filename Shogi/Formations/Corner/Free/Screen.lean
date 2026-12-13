import Shogi.Formations.Corner.Checks

/-!
The local board information used by the three-reply strategy. The six
sites are a,b,c,d,e,v in ThreeReplies.md. A calm site may hold an enemy,
provided it is not an unpromoted knight.
-/
namespace Shogi.Corner.Free
open Formations

inductive Mark where
  | any | blank | target | calm | ally | guard | dragon | knight
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

def sites : List Square := [1,9,10,19,11,18]
abbrev Frame := Square → Mark

def jumper : Piece := ⟨.sente,.knight,false⟩

def Cell (b : Board) (x : Square) : Mark → Prop
  | .any => True
  | .blank => b.get x = none
  | .target => ¬owns b x
  | .calm => ¬owns b x ∧ b.get x ≠ some jumper
  | .ally => owns b x
  | .guard => ∃ r, b.get x = some r ∧ r.side = .gote ∧ major r
  | .dragon => b.get x = some Three.dragon
  | .knight => b.get x = some knight

structure Fits (b : Board) (f : Frame) : Prop where
  root : b.get 0 = some king
  read : ∀ x ∈ sites, Cell b x (f x)

def Mark.ours (m : Mark) : Bool := m == .ally || m == .guard || m == .dragon || m == .knight

def Mark.open (m : Mark) : Bool := m == .blank || m == .target || m == .calm

def Mark.permits (m n : Mark) : Bool :=
  n == .any || n == m || (n == .ally && m.ours) || (n == .guard && m == .dragon) ||
    (n == .target && m.open) || (n == .calm && m == .blank)

def refines (f g : Frame) : Bool := sites.all fun x => (f x).permits (g x)

variable {b : Board} {f g : Frame} {x : Square} {m n : Mark}

theorem Cell.owned (h : Cell b x m) (us : m.ours = true) : owns b x := by
  cases m <;> simp [Mark.ours] at us
  · exact h
  · obtain ⟨r,here,ours,_⟩ := h
    exact ⟨r,here,ours⟩
  · exact ⟨_,h,rfl⟩
  · exact ⟨_,h,rfl⟩

theorem Cell.available (h : Cell b x m) (openAt : m.open = true) : ¬owns b x := by
  cases m <;> simp [Mark.open] at openAt
  · simp [Cell] at h
    simp [owns,h]
  · exact h
  · exact h.1

theorem Cell.relax (h : Cell b x m) (weak : m.permits n = true) : Cell b x n := by
  simp [Mark.permits] at weak
  rcases weak with ((((rfl|rfl)|⟨rfl,us⟩)|⟨rfl,rfl⟩)|⟨rfl,free⟩)|⟨rfl,rfl⟩
  · trivial
  · exact h
  · exact h.owned us
  · exact ⟨Three.dragon,h,rfl,by simp [major,Three.dragon]⟩
  · exact h.available free
  · simp [Cell] at h
    simp [Cell,owns,h]

theorem Fits.relax (h : Fits b f) (weak : refines f g = true) : Fits b g :=
  ⟨h.root,fun x hx => (h.read x hx).relax (List.all_eq_true.mp weak x hx)⟩

/-- Possible hostile rays, on rank zero and on the long diagonal.
    The file ray is treated separately, since a lance can use it. -/
structure Rays where
  row : Bool
  diagonal : Bool
  deriving Repr

def limited (b : Board) (r : Rays) : Prop :=
  ∀ x p, b.get x = some p → p.side = .sente →
    (p.kind = .rook → rank x = 0 → r.row = true) ∧
    (p.kind = .bishop → rank x ≠ 0 → x ≠ 19 → x ≠ 18 → r.diagonal = true)

def screen (f : Frame) (r : Rays) : Bool :=
  ((f 9).ours || (f 9 == .blank && (f 18).ours)) &&
  ((f 1).ours || (!r.row && f 1 == .blank)) &&
  ((f 10).ours || (!r.diagonal && f 10 == .blank)) &&
  ((f 19).ours || f 19 == .blank || f 19 == .calm)

def shieldTest : Bool :=
  squares.all fun x => ([Kind.king,.rook,.bishop,.gold,.silver,.knight,.lance,.pawn]).all fun k =>
    [false,true].all fun pr => [false,true].all fun path =>
      !attacksWith path ⟨.sente,k,pr⟩ x 0 || ([1,9,10] : List Square).contains x ||
      (x == 19 && k == .knight && !pr) ||
      (path && !clearOn [9] x 0 && (x == 18 || !clearOn [18] x 0)) ||
      (path && k == .rook && rank x == 0 && !clearOn [1] x 0) ||
      (path && k == .bishop && rank x != 0 && x != 19 && x != 18 && !clearOn [10] x 0)

set_option maxHeartbeats 5000000 in
theorem shield_ok : shieldTest = true := by decide +kernel


theorem Fits.secure {r : Rays} (h : Fits b f) (prior : limited b r) (ok : screen f r = true) :
    checked b .gote = false := by
  simp [screen] at ok
  obtain ⟨⟨⟨barrier,row⟩,diagonal⟩,jump⟩ := ok
  unfold checked
  rw [king_at_origin _ h.root]
  apply Bool.eq_false_iff.mpr
  intro danger
  obtain ⟨x,inBoard,threat⟩ := List.any_eq_true.mp danger
  cases here : b.get x with
  | none => simp [here] at threat
  | some p =>
    simp [here] at threat
    have enemy : p.side = .sente := by cases e : p.side <;> simp [e] at threat ⊢
    have ray := prior x p here enemy
    have kinds : p.kind ∈ [Kind.king,.rook,.bishop,.gold,.silver,.knight,.lance,.pawn] := by
      cases p.kind <;> simp
    have hit := threat.2
    rw [factor] at hit
    have test := shield_ok
    simp only [shieldTest,List.all_eq_true] at test
    have mark := test x inBoard p.kind kinds p.promoted (by cases p.promoted <;> simp)
      (allows b x 0) (by cases allows b x 0 <;> simp)
    have eq : Piece.mk .sente p.kind p.promoted = p := by cases p; simp_all
    simp [eq,hit] at mark
    have apart : ∀ y ∈ sites, ((f y).ours = true ∨ f y = .blank) → x ≠ y := by
      intro y hy condition same
      subst y
      have cell := h.read x hy
      rcases condition with own|gap
      · obtain ⟨u,atX,us⟩ := cell.owned own
        exact threat.1 ((Option.some.inj (here.symm.trans atX)).symm ▸ us)
      rw [gap] at cell
      simp [Cell,here] at cell
    have clear : ∀ y ∈ sites, (f y).ours = true → allows b x 0 = true →
        clearOn [y] x 0 = true := by
      intro y hy ours
      have lock : held b .gote [y] := by simpa [held,owns] using (h.read y hy).owned ours
      exact open_if _ _ lock
    rcases mark with ((((near|kn)|file)|rook)|bishop)
    · rcases near with link|link|link
      · exact apart 1 (by decide) (by grind) link
      · exact apart 9 (by decide) (by grind) link
      exact apart 10 (by decide) (by grind) link
    · obtain ⟨⟨rfl,kind⟩,prom⟩ := kn
      have asKnight : p = jumper := by cases p; simp_all [jumper]
      rcases jump with (ours|gap)|calm
      · exact apart 19 (by decide) (.inl ours) rfl
      · exact apart 19 (by decide) (.inr gap) rfl
      have cell := h.read 19 (by decide)
      rw [calm] at cell
      exact cell.2 (here.trans (congrArg some asKnight))
    · obtain ⟨⟨path,noB⟩,far⟩ := file
      rcases barrier with ours|⟨_,outer⟩
      · exact Bool.false_ne_true (noB.symm.trans (clear 9 (by decide) ours path))
      rcases far with atV|blocked
      · exact apart 18 (by decide) (.inl outer) atV
      exact Bool.false_ne_true (blocked.symm.trans (clear 18 (by decide) outer path))
    · obtain ⟨⟨⟨path,kind⟩,line⟩,blocked⟩ := rook
      have pin := ray.1 kind line
      have ours : (f 1).ours = true := by grind
      exact Bool.false_ne_true (blocked.symm.trans (clear 1 (by decide) ours path))
    obtain ⟨⟨⟨⟨⟨path,kind⟩,line⟩,other⟩,notV⟩,blocked⟩ := bishop
    have pin := ray.2 kind line other notV
    have ours : (f 10).ours = true := by grind
    exact Bool.false_ne_true (blocked.symm.trans (clear 10 (by decide) ours path))

end Shogi.Corner.Free
