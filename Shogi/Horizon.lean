import Shogi.Game
import Shogi.Material
import Shogi.Enumeration

namespace Shogi

private def words {α : Type} (alphabet : List α) : (n : Nat) → List (Vector α n)
  | 0 => [#v[]]
  | n + 1 => (words alphabet n).flatMap fun xs => alphabet.map fun x => xs.push x

private theorem words_length {α : Type} (alphabet : List α) (n : Nat) :
    (words alphabet n).length = alphabet.length ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ]

private theorem word_exists {α : Type} (alphabet : List α) {n : Nat} (xs : Vector α n)
    (h : ∀ i (hi : i < n), xs[i] ∈ alphabet) : xs ∈ words alphabet n := by
  induction n with
  | zero => simp [words, Vector.eq_empty (xs := xs)]
  | succ n ih =>
    rw [words, List.mem_flatMap]
    have hp : xs.pop ∈ words alphabet n := by
      apply ih
      intro i hi
      rw [Vector.getElem_pop]
      apply h
    refine ⟨xs.pop, hp, List.mem_map.mpr ⟨xs[n], h n (by omega), ?_⟩⟩
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_push]
    split
    · rw [Vector.getElem_pop]
    · have he : i = n := by omega
      subst i
      rfl

private def cells : List (Option Piece) :=
  none :: [Side.sente, .gote].flatMap fun s =>
    (Kind.king :: droppable).flatMap fun k =>
      [some ⟨s, k, false⟩, some ⟨s, k, true⟩]

private theorem cell_exists (p : Option Piece) : p ∈ cells := by
  cases p with
  | none => decide
  | some p =>
    obtain ⟨s, k, promoted⟩ := p
    cases s <;> cases k <;> cases promoted <;> decide

private theorem number_bounded (l : List Nat) (i : Nat) (h : i < l.length) :
    l[i] ≤ l.sum := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have e := ih i (by simpa using h)
      rw [List.getElem_cons_succ, List.sum_cons]
      omega

/-- A finite cover. It deliberately permits impossible combinations, including
    promoted kings. The proof never materializes this list. -/
private noncomputable def cover : List Position :=
  (words cells 81).flatMap fun b =>
    (words (List.range 41) 14).flatMap fun h =>
      [⟨.sente, b, h⟩, ⟨.gote, b, h⟩]

private theorem covered {p : Position} (h : p.material = 40) : p ∈ cover := by
  have hb : p.board ∈ words cells 81 := word_exists _ _ (fun _ _ => cell_exists _)
  have hh : p.hands ∈ words (List.range 41) 14 := by
    apply word_exists
    intro i hi
    have hnum := number_bounded p.hands.toList i (by simpa using hi)
    rw [Vector.getElem_toList] at hnum
    rw [List.mem_range]
    unfold Position.material at h
    omega
  unfold cover
  refine List.mem_flatMap.mpr ⟨p.board, hb, List.mem_flatMap.mpr ⟨p.hands, hh, ?_⟩⟩
  cases p with
  | mk side board hands => cases side <;> simp

def positionBound : Nat := 33 ^ 81 * (41 ^ 14 * 2)

private theorem cover_size : cover.length = positionBound := by
  have cell_count : cells.length = 33 := by decide
  unfold cover positionBound
  simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate_nat, words_length, List.length_range, cell_count]

private theorem bounded_count {α : Type} [BEq α] [LawfulBEq α] (domain xs : List α)
    (member : ∀ x ∈ xs, x ∈ domain) (few : ∀ x, xs.count x ≤ 3) :
    xs.length ≤ 3 * domain.length := by
  induction domain generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs => have := member x (by simp); contradiction
  | cons x domain ih =>
    let rest := xs.filter (fun a => decide ¬(a == x) = true)
    have shorter : rest.length ≤ 3 * domain.length := by
      apply ih
      · intro a ha
        obtain ⟨inside, different⟩ := List.mem_filter.mp ha
        exact (List.mem_cons.mp (member a inside)).resolve_left (by simpa using different)
      · intro a
        by_cases ha : a = x
        · subst a
          rw [List.count_eq_zero_of_not_mem (by simp [rest])]
          decide
        · unfold rest
          rw [List.count_filter (by simpa using ha)]
          apply few
    have hlen : xs.length = xs.count x + rest.length := by
      rw [List.count_eq_countP, ← List.countP_eq_length_filter]
      exact List.length_eq_countP_add_countP _
    rw [List.length_cons]
    have := few x
    omega

def History.live (rules : Rules) (h : History) : Prop :=
  adjudicate rules h (!(continuations h.now).isEmpty) = none

inductive OnPath (rules : Rules) : History → Prop
  | start : OnPath rules Shogi.start
  | step {h : History} {m : Move} {p : Position} (previous : OnPath rules h)
      (live : h.live rules) (move : (m, p) ∈ continuations h.now) : OnPath rules (h.next p)

private theorem fewer_than_four {rules : Rules} {h : History} (live : h.live rules) :
    h.past.count h.now < 3 := by
  unfold History.live adjudicate at live
  apply Classical.byContradiction
  intro hcount
  have hf : h.fourth = true := by simp [History.fourth, Nat.le_of_not_lt hcount]
  rw [hf] at live
  split at live <;> simp at live

private theorem prepend_live {rules : Rules} {h : History} (live : h.live rules)
    (few : ∀ p, h.past.count p ≤ 3) : ∀ p, (h.now :: h.past).count p ≤ 3 := by
  intro p
  by_cases hp : h.now = p
  · subst p
    rw [List.count_cons_self]
    exact fewer_than_four live
  · rw [List.count_cons_of_ne hp]
    exact few p

private theorem reachable_cover {rules : Rules} {h : History} (path : OnPath rules h) :
    h.now.material = 40 ∧ (∀ p ∈ h.past, p ∈ cover) ∧ (∀ p, h.past.count p ≤ 3) := by
  induction path with
  | start => exact ⟨initial_material, by simp [start], by simp [start]⟩
  | @step h m p previous live move ih =>
    obtain ⟨material, inside, few⟩ := ih
    have legal := (continuation_iff _ _ _).mp move
    refine ⟨(play_invariants legal).1.trans material, ?_, prepend_live live few⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact covered material
    · exact inside q hq

def horizon : Rules → Nat
  | .wcsc36 => 320
  | .jsa => 3 * positionBound

/-- Every live play prefix fits strictly below the exploration horizon. -/
theorem live_below_horizon {rules : Rules} {h : History} (path : OnPath rules h)
    (live : h.live rules) : h.past.length < horizon rules := by
  cases rules with
  | wcsc36 =>
    change h.past.length < 320
    unfold History.live adjudicate at live
    apply Classical.byContradiction
    intro ge
    have hc : atLimit .wcsc36 h = true := by simp [atLimit, Nat.le_of_not_lt ge]
    rw [hc] at live
    split at live
    · contradiction
    · split at live <;> simp at live
  | jsa =>
    obtain ⟨mass, inside, few⟩ := reachable_cover path
    have bound := bounded_count cover (h.now :: h.past) (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact covered mass
      · exact inside q hq) (prepend_live live few)
    rw [cover_size, List.length_cons] at bound
    exact bound

/-- Adding arbitrary extra plies beyond the horizon cannot change the tree. -/
theorem explore_stable {rules : Rules} {h : History} (path : OnPath rules h)
    (fuel extra : Nat) (enough : horizon rules ≤ h.past.length + fuel) :
    explore rules (fuel + extra) h = explore rules fuel h := by
  induction fuel generalizing h with
  | zero =>
    rw [explore.eq_def, explore.eq_1]
    cases done : adjudicate rules h (!(continuations h.now).isEmpty) with
    | some result => simp [done]
    | none =>
      have := live_below_horizon path done
      omega
  | succ fuel ih =>
    rw [Nat.succ_add, explore.eq_2, explore.eq_2]
    cases done : adjudicate rules h (!(continuations h.now).isEmpty) with
    | some => rfl
    | none =>
      have same :
          (continuations h.now).map (fun r => explore rules (fuel + extra) (h.next r.2)) =
          (continuations h.now).map (fun r => explore rules fuel (h.next r.2)) := by
        apply List.map_congr_left
        rintro ⟨m, p⟩ move
        apply ih (.step path done move)
        simp only [History.next, List.length_cons]
        omega
      simp only [same]

theorem root_stable (rules : Rules) (extra : Nat) :
    explore rules (horizon rules + extra) start = explore rules (horizon rules) start :=
  explore_stable .start _ _ (by simp [start])

noncomputable def association := explore .jsa (horizon .jsa) start

end Shogi
