import Shogi.Formations.Corner.Charges

/-!
Placement limits and propagation of occupancy across the far ranks.
-/

namespace Shogi.Corner
section
open Formations

def five (f : Nat → Nat) := f 0 + f 1 + f 2 + f 3 + f 4
def nine (f : Nat → Nat) := five f + f 5 + f 6 + f 7 + f 8
def occupiedCount (b : Board) (x : Nat) := tally (filled b x)
def amount (b : Board) (tag : Piece → Bool) (x : Nat) := total b x tag

def nativeKnight (r : Piece) : Bool := r.kind == .knight
def advancedKnight (r : Piece) : Bool := nativeKnight r && r.promoted
def nativeLance (r : Piece) : Bool := r.kind == .lance
def large (r : Piece) := r.kind = .rook ∨ r.kind = .bishop

/-- Only upper bounds from the stock are needed. Every placement here
    uses the standard orientation with Gote at the top. -/
structure Placement (b : Board) : Prop where
  kings : ordinaryKings b
  fewMajors : ∀ xs : List Square, xs.Nodup →
    (∀ s ∈ xs, ∃ r, b.get s = some r ∧ large r) → xs.length ≤ 4
  knights : nine (amount b nativeKnight) ≤ 4
  lances : nine (amount b nativeLance) ≤ 4
  single : ∀ x, x < 9 → total b x filePawn ≤ 1
  men : nine (occupiedCount b) ≤ 39
  active : ∀ s r, b.get s = some r → r.side = .gote →
    r.promoted = true ∨ deadRank .gote r.kind s = false

variable {b : Board} {p : Position} {x y i : Nat}

theorem all_majors (supply : Placement b) (full : intact b) {s : Square} {r : Piece}
    (cell : b.get s = some r) (big : large r) : r.side = .gote ∧ r.promoted = true := by
  by_cases on : s ∈ guards
  · obtain ⟨_,here,us,role⟩ := full.1.held s (guard_letter on) (by simp)
    rw [cell] at here
    have eq := Option.some.inj here
    exact eq.symm ▸ And.intro us (role on).2
  have bound := supply.fewMajors (s :: guards) (List.nodup_cons.mpr ⟨on,by decide⟩)
  have tooMany : (s :: guards).length ≤ 4 := by
    apply bound
    intro a h
    rcases List.mem_cons.mp h with rfl | on
    · exact ⟨r,cell,big⟩
    obtain ⟨u,here,_,role⟩ := full.1.held a (guard_letter on) (by simp)
    exact ⟨u,here,(role on).1⟩
  simp [guards] at tooMany

theorem no_enemy_major (supply : Placement b) (full : intact b) : noAttackingMajor b := by
  intro s r cell enemy
  have small : ¬ large r := by
    intro large
    have own := (all_majors supply full cell large).1
    simp [own] at enemy
  simpa [large] using small

theorem movement_rules (supply : Placement b) (full : intact b) : MovementRules b :=
  ⟨fun _ _ cell _ large => (all_majors supply full cell large).2, supply.active⟩

theorem knight_partition (x : Nat) :
    total b x jumper + total b x advancedKnight ≤ total b x nativeKnight := by
  have h := @charge_tally (fun y => field b x y jumper)
    (fun y => field b x y advancedKnight) (fun y => field b x y nativeKnight)
    (fun y => field b x y nativeKnight) (fun _ => false) (List.range 9) (by
      intro i hi
      cases cell : b.get (square x i) with
      | none => simp [field,cell]
      | some r =>
        simp [field,cell,jumper,advancedKnight,nativeKnight]
        grind)
  simpa [total,tally,show ((List.range 9).filter (fun _ => false)).length = 0 by decide] using h.2.2

theorem minor_partition (x : Nat) :
    total b x longMinor ≤ total b x jumper + total b x nativeLance := by
  have h := @charge_tally (fun _ => false) (fun y => field b x y longMinor)
    (fun _ => false) (fun y => field b x y jumper)
    (fun y => field b x y nativeLance) (List.range 9) (by
      intro i hi
      cases cell : b.get (square x i) with
      | none => simp [field,cell]
      | some r =>
        simp [field,cell,longMinor,nativeLance]
        grind)
  simpa [total,tally,show ((List.range 9).filter (fun _ => false)).length = 0 by decide] using h.2.2

theorem budgets (supply : Placement b) (full : intact b) :
    five (amount b jumper) ≤ 3 ∧ five (amount b longMinor) ≤ 7 := by
  have once : 0 < total b 0 advancedKnight := by
    apply List.length_filter_pos_iff.mpr
    have early : b.get (square 0 1) = some knight := full.2
    exact ⟨1,by decide,by simp [field,early,advancedKnight,nativeKnight,knight]⟩
  have k := supply.knights
  have l := supply.lances
  have x0 := knight_partition (b:=b) 0
  have x1 := knight_partition (b:=b) 1
  have x2 := knight_partition (b:=b) 2
  have x3 := knight_partition (b:=b) 3
  have x4 := knight_partition (b:=b) 4
  have y0 := minor_partition (b:=b) 0
  have y1 := minor_partition (b:=b) 1
  have y2 := minor_partition (b:=b) 2
  have y3 := minor_partition (b:=b) 3
  have y4 := minor_partition (b:=b) 4
  simp only [nine,five,amount] at k l ⊢
  omega

end

section
open Formations

variable {b : Board} {p : Position} {x y i : Nat}

/-- No unpromoted knight stands on the penultimate rank. -/
theorem penultimate (rules : MovementRules b) (block : Blocked b)
    (hx : x < 9) (occupied : filled b x 7 = true) : filled b x 8 = true := by
  obtain ⟨r,cell,us⟩ := at_iff.mp occupied
  have regular : jumper r = false := by
    apply Bool.eq_false_iff.mpr
    intro jump
    have := knight_alive rules (by decide) cell us jump
    omega
  apply transfer rules block hx (by decide) hx (by decide) cell us
  exact Or.inr (.inl ⟨regular,by omega,by omega⟩)

/-- A last-rank man can move sideways and back, or diagonally back. -/
theorem spread (rules : MovementRules b) (block : Blocked b) (hx : x < 9) (hi : i < 9)
    (adj : i+1 = x ∨ i = x+1) (occ : filled b x 8 = true) :
    filled b i 8 = true ∧ (filled b x 7 = true ∨ filled b i 7 = true) := by
  obtain ⟨r,cell,us⟩ := at_iff.mp occ
  have active : minor r = false := by
    apply Bool.eq_false_iff.mpr
    intro light
    have := light_alive rules (by decide) cell us light
    omega
  cases mode : diagonal r
  · constructor
    · apply transfer rules block hx (by decide) hi (by decide) cell us
      exact Or.inr (.inr (.inr (.inr ⟨active,mode,.inl ⟨dx1 adj,by omega⟩⟩)))
    · left
      apply transfer rules block hx (by decide) hx (by decide) cell us
      exact Or.inr (.inr (.inr (.inr ⟨active,mode,.inr ⟨by omega,by omega⟩⟩)))
  · have side : filled b i 7 = true := by
      apply transfer rules block hx (by decide) hi (by decide) cell us
      exact Or.inr (.inr (.inr (.inl ⟨active,mode,dx1 adj,by omega⟩)))
    exact ⟨penultimate rules block hi side,Or.inr side⟩

theorem starts_full (ctx : Faced p) (full : intact p.board) (supply : Placement p.board)
    (stuck : ¬mobile p) (hx : x < 4) (hy : y < 3 ∨ (x < 3 ∧ y = 3)) :
    filled p.board x y = true := by
  have table : ∀ i j : Fin 4, j.val < 3 ∨ i.val < 3 → square i j ∈ controlSet := by
    decide +kernel
  exact at_iff.mpr (constrained ctx full (no_enemy_major supply full) stuck
    (table ⟨x,hx⟩ ⟨y,by omega⟩ (by simp;omega)))

theorem full_stack (rules : MovementRules b) (block : Blocked b)
    (hx : x < 9) (start : filled b x 0 = true) (zero : total b x jumper = 0)
    (hy : y < 9) : filled b x y = true := by
  induction y with
  | zero => exact start
  | succ y prev =>
    have filledAbove := prev (by omega)
    cases step : filled b x (y+1)
    · have gap : (gaps (mask b x)).testBit y = true :=
        (gap_at (by omega)).mpr ⟨filledAbove,by omega,step⟩
      have jump := gap_forces rules block hx (by omega) gap
      have impossible : 0 < total b x jumper :=
        List.length_filter_pos_iff.mpr ⟨y,List.mem_range.mpr (by omega),jump⟩
      omega
    rfl

theorem bottom_row (ctx : Faced p) (full : intact p.board) (supply : Placement p.board)
    (stuck : ¬mobile p) : ∀ i, i < 9 → filled p.board i 8 = true := by
  have few := (budgets supply full).1
  simp only [five,amount] at few
  have most : ∃ x, x < 4 ∧ total p.board x jumper = 0 := by
    apply Classical.byContradiction
    intro none
    have pos : ∀ x : Nat, x < 4 → total p.board x jumper ≠ 0 :=
      fun a ha h => none ⟨a,ha,h⟩
    have p0 := pos 0 (by decide)
    have p1 := pos 1 (by decide)
    have p2 := pos 2 (by decide)
    have p3 := pos 3 (by decide)
    omega
  obtain ⟨x,hx,none⟩ := most
  have rules := movement_rules supply full
  have blocks := blocked ctx full (no_enemy_major supply full) stuck
  have seed := starts_full (y:=0) ctx full supply stuck hx (.inl (by decide))
  have first := full_stack rules blocks (by omega) seed none (show 8 < 9 by decide)
  have grow : ∀ n i, i < 9 → i-x+(x-i) ≤ n → filled p.board i 8 = true := by
    intro n
    induction n with
    | zero =>
      intro i _ bound
      have : i = x := by omega
      exact this.symm ▸ first
    | succ n prev =>
      intro i hi bound
      by_cases eq : i = x
      · exact eq.symm ▸ first
      by_cases smaller : i < x
      · have next := prev (i+1) (by omega) (by omega)
        exact (spread rules blocks (by omega) hi (by omega) next).1
      have last := prev (i-1) (by omega) (by omega)
      exact (spread rules blocks (by omega) hi (by omega) last).1
  exact fun i hi => grow 9 i hi (by omega)

theorem at_least (bottom : filled b x 8 = true) :
    1 + (filled b x 7).toNat ≤ occupiedCount b x := by
  unfold occupiedCount tally
  rw [show List.range 9 = List.range 7 ++ [7,8] by decide,List.filter_append,List.length_append]
  cases before : filled b x 7 <;> simp [before,bottom] <;> omega

theorem tail_size (ctx : Faced p) (full : intact p.board) (supply : Placement p.board)
    (stuck : ¬mobile p) :
    6 ≤ occupiedCount p.board 5 + occupiedCount p.board 6 +
      occupiedCount p.board 7 + occupiedCount p.board 8 := by
  have rules := movement_rules supply full
  have blocks := blocked ctx full (no_enemy_major supply full) stuck
  have bottom := bottom_row ctx full supply stuck
  have pair : ∀ x i : Nat, i = x+1 → i < 9 →
      3 ≤ occupiedCount p.board x + occupiedCount p.board i := by
    intro x i adj hi
    have left := bottom x (by omega)
    have right := bottom i hi
    have a := at_least left
    have c := at_least right
    rcases (spread rules blocks (by omega) hi (.inr adj) left).2 with h | h
    · simp [h] at a
      omega
    · simp [h] at c
      omega
  have a := pair 5 6 rfl (by decide)
  have b := pair 7 8 rfl (by decide)
  omega

end

end Shogi.Corner
