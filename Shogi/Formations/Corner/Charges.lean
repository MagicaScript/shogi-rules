import Shogi.Formations.Corner.Movement
import Shogi.Formations.Corner.Files

/-!
Read a board as nine-bit files. Each gap needs an ordinary knight.
The remaining restricted squares can use one pawn per file.
-/

namespace Shogi.Corner
section
variable {b : Board} {x y : Nat}

def tally (f : Nat → Bool) := ((List.range 9).filter f).length

def total (b : Board) (x : Nat) (f : Piece → Bool) := tally (fun y => field b x y f)

def mask (b : Board) (x : Nat) : Fin 512 :=
  let bits := BitVec.ofBoolListLE ((List.range 9).map (filled b x))
  ⟨bits.toNat,by simpa [bits] using bits.isLt⟩

theorem read_mask (hy : y < 9) : (mask b x).val.testBit y = filled b x y := by
  unfold mask
  rw [BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE]
  simp [List.getD,hy]

theorem count_mask : population (mask b x) = tally (filled b x) := by
  unfold population tally
  congr 1
  apply List.filter_congr
  intro i hi
  exact read_mask (List.mem_range.mp hi)

theorem topBit {m : Nat} (bound : m < 512) (hy : 9 ≤ y) : m.testBit y = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0 < 2) hy)

theorem allBits (hy : y < 9) : (511 : Nat).testBit y = true :=
  (by decide +kernel : ∀ i : Fin 9, (511 : Nat).testBit i = true) ⟨y,hy⟩

def leftMask (b : Board) (x : Nat) : Nat := if x = 0 then 511 else mask b (x-1)
def rightMask (b : Board) (x : Nat) : Nat := if x = 4 then 511 else mask b (x+1)
def adjacent (b : Board) (x : Nat) : Nat := leftMask b x &&& rightMask b x
def aside (b : Board) (x : Nat) : Nat := 511 ^^^ adjacent b x

theorem left_bound : leftMask b x < 512 := by
  unfold leftMask
  split
  · decide
  exact (mask b _).isLt

theorem adjacent_bound : adjacent b x < 512 :=
  Nat.lt_of_le_of_lt Nat.and_le_left left_bound

theorem pair_full (hx : x < 5) (hy : y < 9)
    (block : ∀ i, i < 5 → (i+1 = x ∨ i = x+1) → filled b i y = true) :
    (adjacent b x).testBit y = true := by
  simp only [adjacent,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · unfold leftMask
    split
    · exact allBits hy
    rw [read_mask hy]
    exact block _ (by omega) (by omega)
  · unfold rightMask
    split
    · exact allBits hy
    rw [read_mask hy]
    exact block _ (by omega) (by omega)

theorem aside_clear (hx : x < 5) (hy : y < 9)
    (block : ∀ i, i < 5 → (i+1 = x ∨ i = x+1) → filled b i y = true) :
    (aside b x).testBit y = false := by
  simp [aside,Nat.testBit_xor,allBits hy,pair_full hx hy block]

theorem gap_at (hy : y < 9) :
    (gaps (mask b x)).testBit y = true ↔
      filled b x y = true ∧ y < 8 ∧ filled b x (y+1) = false := by
  simp only [gaps,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_xor,Nat.add_comm 1 y,
    read_mask hy]
  by_cases top : y+1 < 9
  · simp [allBits top,read_mask top,show y < 8 by omega]
  simp [topBit (mask b x).isLt (Nat.not_lt.mp top),topBit (m:=511) (by decide)
    (Nat.not_lt.mp top),show ¬ y < 8 by omega]

def restricted (b : Board) (x : Nat) :=
  let m : Nat := mask b x
  let openSide := aside b x
  let forward := openSide >>> 1
  let back := openSide <<< 1
  let gold := openSide ||| forward ||| ((511 ^^^ m) <<< 1) ||| gaps m
  m &&& gold &&& (forward ||| back)

def additional (b : Board) (x : Nat) :=
  restricted b x &&& (511 ^^^ gaps (mask b x))

def fileCharge (b : Board) (x : Nat) :=
  bill (leftMask b x) (mask b x) (rightMask b x)

theorem split_charge :
    fileCharge b x =
      if gaps (mask b x) &&& (adjacent b x >>> 2) != gaps (mask b x) then 8
      else if restricted b x &&& 256 != 0 then 8
      else jumps (mask b x) + (count (additional b x) - 1) := rfl

end

section
variable {b : Board} {x y j : Nat} {r : Piece}

theorem dx1 {i x : Nat} (h : i+1 = x ∨ i = x+1) : ((i : Int) - x).natAbs = 1 := by omega

theorem pair_step (rules : MovementRules b) (block : Blocked b)
    (hx : x < 5) (hy : y < 9) (hj : j < 9)
    (cell : b.get (square x y) = some r) (us : r.side = .gote)
    (motion : reaches r 1 ((j : Int)-y)) : (adjacent b x).testBit j = true := by
  apply pair_full hx hj
  intro i hi beside
  apply transfer rules block (by omega) hy (by omega) hj cell us
  rw [dx1 beside]
  exact motion

theorem pair_covered (rules : MovementRules b) (block : Blocked b)
    (hx : x < 5) (hy : y < 9) (hj : j < 9)
    (cell : b.get (square x y) = some r) (us : r.side = .gote)
    (motion : reaches r 1 ((j : Int)-y)) : (aside b x).testBit j = false := by
  have cover := pair_step rules block hx hy hj cell us motion
  simp [aside,Nat.testBit_xor,allBits hj,cover]

theorem gap_forces (rules : MovementRules b) (block : Blocked b)
    (hx : x < 9) (hy : y < 9) (gap : (gaps (mask b x)).testBit y = true) :
    field b x y jumper = true := by
  obtain ⟨occ,below,empty⟩ := (gap_at hy).mp gap
  obtain ⟨r,cell,us⟩ := at_iff.mp occ
  cases knight : jumper r with
  | true => simp [field,cell,us,knight]
  | false =>
    have forward : filled b x (y+1) = true := by
      apply transfer rules block hx hy hx (by omega) cell us
      exact Or.inr (.inl ⟨knight,by omega,by omega⟩)
    simp [empty] at forward

theorem gaps_bound : gaps (mask b x) < 512 :=
  Nat.lt_of_le_of_lt Nat.and_le_left (mask b x).isLt

theorem clear_jump (rules : MovementRules b) (block : Blocked b)
    (hx : x < 5) : gaps (mask b x) &&& (adjacent b x >>> 2) = gaps (mask b x) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_shiftRight]
  cases gap : (gaps (mask b x)).testBit i
  · rfl
  have row : i < 9 := by
    by_cases high : 9 ≤ i
    · simp [topBit gaps_bound high] at gap
    omega
  have must := gap_forces rules block (by omega) row gap
  simp [field,Option.any_eq_true] at must
  obtain ⟨r,cell,us,knight⟩ := must
  have alive := knight_alive rules row cell us knight
  have cover : (adjacent b x).testBit (2+i) = true := by
    apply pair_step rules block hx row (by omega) cell us
    exact Or.inl ⟨knight,rfl,by omega⟩
  simp [cover]

theorem excluded {m : Nat} (h : m < 512) : (511 ^^^ m) < 512 :=
  Nat.xor_lt_two_pow (n:=9) (by decide) h

theorem forbids_restriction (rules : MovementRules b) (block : Blocked b)
    (hx : x < 5) (hy : y < 9) (cell : b.get (square x y) = some r)
    (us : r.side = .gote) (other : minor r = false) :
    (restricted b x).testBit y = false := by
  have forward : (aside b x >>> 1).testBit y = false := by
    rw [Nat.testBit_shiftRight]
    by_cases inRange : 1+y < 9
    · apply pair_covered rules block hx hy inRange cell us
      exact Or.inr (.inr (.inl ⟨other,rfl,by omega⟩))
    exact topBit (excluded adjacent_bound) (by omega)
  cases sil : diagonal r with
  | true =>
    have backward : (aside b x <<< 1).testBit y = false := by
      rw [Nat.testBit_shiftLeft]
      by_cases possible : y ≥ 1
      · have cover : (aside b x).testBit (y-1) = false := by
          apply pair_covered rules block hx hy (by omega) cell us
          exact Or.inr (.inr (.inr (.inl ⟨other,sil,rfl,by omega⟩)))
        simp [cover]
      simp [possible]
    simp [restricted,Nat.testBit_and,Nat.testBit_or,forward,backward]
  | false =>
    have side : (aside b x).testBit y = false := by
      apply pair_covered rules block hx hy hy cell us
      exact Or.inr (.inr (.inr (.inr ⟨other,sil,.inl ⟨rfl,by omega⟩⟩)))
    have back : ((511 ^^^ (mask b x).val) <<< 1).testBit y = false := by
      rw [Nat.testBit_shiftLeft]
      by_cases possible : y ≥ 1
      · have prior : y-1 < 9 := by omega
        have step : filled b x (y-1) = true := by
          apply transfer rules block (by omega) hy (by omega) prior cell us
          exact Or.inr (.inr (.inr (.inr ⟨other,sil,.inr ⟨by omega,by omega⟩⟩)))
        simp [Nat.testBit_xor,allBits prior,read_mask prior,step]
      simp [possible]
    have openFront : (gaps (mask b x)).testBit y = false := by
      apply Bool.eq_false_iff.mpr
      intro gap
      have knight := gap_forces rules block (by omega) hy gap
      simp [field,cell,us] at knight
      simp [minor,longMinor,knight] at other
    simp [restricted,Nat.testBit_and,Nat.testBit_or,forward,side,back,openFront]

theorem restricted_minor (rules : MovementRules b) (block : Blocked b)
    (hx : x < 5) (hy : y < 9) (seat : (restricted b x).testBit y = true) :
    field b x y minor = true ∧ y < 8 := by
  have occ : filled b x y = true := by
    simp only [restricted,Nat.testBit_and,Bool.and_eq_true,read_mask hy] at seat
    exact seat.1.1
  obtain ⟨r,cell,us⟩ := at_iff.mp occ
  cases isLight : minor r
  · have := forbids_restriction rules block hx hy cell us isLight
    simp [seat] at this
  exact ⟨by simp [field,cell,us,isLight],light_alive rules hy cell us isLight⟩

theorem no_dead_bottom (rules : MovementRules b) (block : Blocked b)
    (hx : x < 5) : restricted b x &&& 256 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,show 256 = 2^8 by decide,Nat.testBit_two_pow]
  by_cases atEnd : 8 = i
  · subst i
    have closed : (restricted b x).testBit 8 = false := by
      apply Bool.eq_false_iff.mpr
      intro openAtBottom
      have := restricted_minor rules block hx (by decide) openAtBottom
      omega
    simp [closed]
  simp [atEnd]

theorem charge_tally {g v n a f : Nat → Bool} (l : List Nat)
    (cover : ∀ i ∈ l, (g i = true → n i = true ∧ a i = true ∧ v i = false) ∧
      (v i = true → a i = true ∨ f i = true)) :
    (l.filter g).length ≤ (l.filter n).length ∧
    (l.filter g).length ≤ (l.filter a).length ∧
    (l.filter g).length + (l.filter v).length ≤ (l.filter a).length + (l.filter f).length := by
  induction l with
  | nil => simp
  | cons i rest ih =>
    have step := cover i (by simp)
    have prev := ih (fun j hj => cover j (by simp [hj]))
    simp only [List.filter_cons]
    split <;> split <;> split <;> split <;> split <;> grind [List.length_cons]

theorem charges (rules : MovementRules b) (block : Blocked b) (hx : x < 5)
    (single : total b x filePawn ≤ 1) :
    jumps (mask b x) ≤ total b x jumper ∧ fileCharge b x ≤ total b x longMinor := by
  let g := (gaps (mask b x)).testBit
  let v := (additional b x).testBit
  let n := fun y => field b x y jumper
  let a := fun y => field b x y longMinor
  let f := fun y => field b x y filePawn
  have pair : ∀ i ∈ List.range 9, (g i = true → n i = true ∧ a i = true ∧ v i = false) ∧
      (v i = true → a i = true ∨ f i = true) := by
    intro i hi
    have row := List.mem_range.mp hi
    constructor
    · intro forced
      have must := gap_forces rules block (by omega) row (show (gaps (mask b x)).testBit i = true from forced)
      refine ⟨must,?_,?_⟩
      · simp [field,Option.any_eq_true] at must
        obtain ⟨r,cell,side,kn⟩ := must
        simp [a,field,cell,side,longMinor,kn]
      · unfold g at forced
        simp [v,additional,Nat.testBit_and,Nat.testBit_xor,allBits row,forced]
    · intro cut
      simp only [v,additional,Nat.testBit_and,Bool.and_eq_true] at cut
      have light := (restricted_minor rules block hx row cut.1).1
      simp [field,Option.any_eq_true] at light
      obtain ⟨r,cell,side,small⟩ := light
      simp [a,f,field,cell,side]
      simpa [minor] using small
  have bounds := charge_tally (List.range 9) pair
  have limit : additional b x < 512 :=
    Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left
      (Nat.lt_of_le_of_lt Nat.and_le_left (mask b x).isLt))
  rw [split_charge,clear_jump rules block hx,no_dead_bottom rules block hx]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  have eq : jumps (mask b x) = tally g := count_ok ⟨_,gaps_bound⟩
  have eq' : count (additional b x) = tally v := count_ok ⟨_,limit⟩
  rw [eq,eq']
  change tally f ≤ 1 at single
  change tally g ≤ tally n ∧ tally g + (tally v - 1) ≤ tally a
  change tally g ≤ tally n ∧ tally g ≤ tally a ∧ tally g + tally v ≤ tally a + tally f at bounds
  omega

end

end Shogi.Corner
