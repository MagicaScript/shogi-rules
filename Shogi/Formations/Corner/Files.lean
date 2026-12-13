/-!
The first five files of a blocked two-reply formation. A bit at index y
represents a friendly occupant on rank y. A file is a number below 512.
-/

namespace Shogi.Corner

/-- Count set bits in a nine-bit file by combining adjacent fields.
    The kernel checks this formula on every file in count_ok. -/
def count (m : Nat) : Nat :=
  let a := m - ((m >>> 1) &&& 341)
  let b := (a &&& 819) + ((a >>> 2) &&& 819)
  let c := (b + (b >>> 4)) &&& 3855
  (c &&& 255) + (c >>> 8)

/-- Going downward, a filled square followed by a gap forces a knight. -/
def gaps (m : Nat) := m &&& ((511 ^^^ m) >>> 1)
def jumps (m : Nat) := count (gaps m)

/-- Required knights and lances on the middle file. Charge eight
    for a missing knight landing or an impossible last-rank piece.
    Count a pawn against one additional restricted square per file. -/
def bill (l m r : Nat) : Nat :=
  let gap := gaps m
  if gap &&& ((l &&& r) >>> 2) != gap then 8 else
  let beside := 511 ^^^ (l &&& r)
  let front := beside >>> 1
  let back := beside <<< 1
  let gold := beside ||| front ||| ((511 ^^^ m) <<< 1) ||| gap
  let limited := m &&& gold &&& (front ||| back)
  if limited &&& 256 != 0 then 8 else
  count gap + (count (limited &&& (511 ^^^ gap)) - 1)

/-- Short candidate lists keep the kernel calculation small.
    The covers lemmas check that all feasible masks occur. -/
def first (cap : Nat) : List Nat :=
  if cap == 0 then [511] else
  if cap == 1 then
    [271, 287, 319, 383, 399, 415, 447, 463, 479, 495, 511] else
    [271, 287, 303, 319, 335, 351, 367, 383, 399, 415, 431, 447,
     463, 479, 495, 511]

def fourth (cap : Nat) : List Nat :=
  if cap == 0 then [511] else
  if cap == 1 then
    [263, 271, 287, 319, 383, 391, 399, 415, 447, 455, 463, 479,
     487, 495, 503, 511] else
  if cap == 2 then
    [263, 271, 279, 287, 295, 303, 311, 319, 327, 335, 351, 359,
     367, 375, 383, 391, 399, 407, 415, 423, 431, 439, 447, 455,
     463, 471, 479, 487, 495, 503, 511] else
    [263, 271, 279, 287, 295, 303, 311, 319, 327, 335, 343, 351,
     359, 367, 375, 383, 391, 399, 407, 415, 423, 431, 439, 447,
     455, 463, 471, 479, 487, 495, 503, 511]

def fifth (cap room : Nat) : List Nat :=
  if room ≤ 1 then [256] else
  if cap == 0 then [256, 384, 448, 480, 496, 504, 508, 510, 511] else
  if room ≤ 2 then [256, 257, 258, 260, 264, 272, 288, 320, 384] else
  if room ≤ 3 then
    [256, 257, 258, 259, 260, 261, 262, 264, 265, 266, 268, 272,
     273, 274, 276, 280, 288, 289, 290, 292, 296, 304, 320, 321,
     322, 324, 328, 336, 352, 384, 385, 386, 388, 392, 400, 416,
     448] else (List.range 256).map (· + 256)

/-- The inputs a through e are five consecutive files, starting at
    the king's edge. Reject by the number of jumps, total charge or area. -/
def leaves (a b : Nat) : Bool :=
  let k := jumps a + jumps b
  let s := bill 511 a b
  s > 7 ||
  (first (3-k)).all fun c =>
  let t := s + bill a b c
  let j := k + jumps c
  t > 7 ||
  (fourth (3-j)).all fun d =>
  let u := t + bill b c d
  let h := count a + count b + count c + count d
  h > 32 || u > 7 ||
  (fifth (3 - (j + jumps d)) (33-h)).all fun e =>
  h + count e > 33 ||
  j + jumps d + jumps e > 3 ||
  u + bill c d e + bill d e 511 > 7

def test : Bool := (first 3).all fun a => (first (3-jumps a)).all (leaves a)

set_option maxHeartbeats 10000000 in
theorem obstruction : test = true := by decide +kernel

set_option maxRecDepth 6000

def population (m : Nat) := ((List.range 9).filter (fun i => m.testBit i)).length

theorem count_ok : ∀ m : Fin 512,
    count m = population m := by decide +kernel

theorem covers_first : ∀ (n : Fin 4) (m : Fin 512), m.val &&& 271 = 271 →
    jumps m ≤ n.val → m.val ∈ first n := by decide +kernel

theorem covers_fourth : ∀ (n : Fin 4) (m : Fin 512), m.val &&& 263 = 263 →
    jumps m ≤ n.val → m.val ∈ fourth n := by decide +kernel

theorem covers_fifth_basic : ∀ m : Fin 512, m.val &&& 256 = 256 →
    256 ≤ m.val ∧ 1 ≤ count m ∧
    (count m ≤ 1 → m.val ∈ fifth 1 1) ∧
    (jumps m ≤ 0 → m.val ∈ fifth 0 7) ∧
    (count m ≤ 2 → m.val ∈ fifth 1 2) ∧
    (count m ≤ 3 → m.val ∈ fifth 1 3) := by decide +kernel

theorem covers_fifth (m : Fin 512) (n room : Nat) (base : m.val &&& 256 = 256)
    (j : jumps m ≤ n) (h : count m ≤ room) : m.val ∈ fifth n room := by
  obtain ⟨bound,_,one,none,two,three⟩ := covers_fifth_basic m base
  unfold fifth
  split
  · exact one (by omega)
  split
  · rename_i eq
    have : n = 0 := beq_iff_eq.mp eq
    exact none (by omega)
  split
  · exact two (by omega)
  split
  · exact three (by omega)
  exact List.mem_map.mpr ⟨m.val-256,List.mem_range.mpr (by omega),by omega⟩

/-- The finite occupation bound. Bit zero is the defender's home rank.
    The fifth file receives free blockers on its right. -/
theorem five_files (a b c d e : Fin 512)
    (ha : a.val &&& 271 = 271) (hb : b.val &&& 271 = 271)
    (hc : c.val &&& 271 = 271) (hd : d.val &&& 263 = 263)
    (he : e.val &&& 256 = 256)
    (knights : jumps a + jumps b + jumps c + jumps d + jumps e ≤ 3)
    (budget : bill 511 a b + bill a b c + bill b c d + bill c d e + bill d e 511 ≤ 7) :
    34 ≤ population a + population b + population c + population d + population e := by
  rw [← count_ok a, ← count_ok b, ← count_ok c, ← count_ok d, ← count_ok e]
  have aok := covers_first ⟨3,by decide⟩ a ha (by simp; omega)
  have bok := covers_first ⟨3-jumps a,by omega⟩ b hb (by simp; omega)
  have cok := covers_first ⟨3-(jumps a+jumps b),by omega⟩ c hc (by simp; omega)
  have dok := covers_fourth ⟨3-(jumps a+jumps b+jumps c),by omega⟩ d hd (by simp; omega)
  have positive := (covers_fifth_basic e he).2.1
  have result := obstruction
  simp only [test,leaves,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at result
  rcases result a aok b bok with bad | rest
  · omega
  rcases rest c cok with bad | rest
  · omega
  rcases rest d dok with bad | rest
  · omega
  apply Nat.le_of_not_lt
  intro tooSmall
  have eok := covers_fifth e (3-(jumps a+jumps b+jumps c+jumps d))
    (33-(count a+count b+count c+count d)) he (by omega) (by omega)
  have bad := rest e eok
  omega

end Shogi.Corner
