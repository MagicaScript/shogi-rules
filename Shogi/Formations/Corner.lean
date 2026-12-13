import Shogi.Formations.Corner.Counting

/-!
Two legal board replies from a home corner in standard shogi.
-/

namespace Shogi.Corner
open Formations

variable {p : Position}

theorem intact_iff (b : Board) : intact b ↔
    b.get 0 = some king ∧ b.get 9 = some knight ∧
    ∀ s ∈ [1,10,19,11], ∃ r, b.get s = some r ∧ r.side = .gote ∧ major r := by
  constructor
  · rintro ⟨shape,piece⟩
    refine ⟨shape.royal,piece,?_⟩
    intro s atGuard
    obtain ⟨r,cell,us,role⟩ := shape.held s (guard_letter atGuard) (by simp)
    exact ⟨r,cell,us,role atGuard⟩
  · rintro ⟨royal,piece,placed⟩
    refine ⟨⟨royal,by decide,by simp,?_⟩,piece⟩
    intro s belongs _
    by_cases atKnight : s = 9
    · subst s
      exact ⟨knight,piece,rfl,by simp [guards]⟩
    have atGuard : s ∈ guards := by simp [letters] at belongs; simp [guards]; grind
    obtain ⟨r,cell,us,role⟩ := placed s atGuard
    exact ⟨r,cell,us,fun _ => role⟩

theorem first_masks : ∀ m : Fin 512, m.val.testBit 0 = true → m.val.testBit 1 = true →
    m.val.testBit 2 = true → m.val.testBit 3 = true → m.val.testBit 8 = true →
    m.val &&& 271 = 271 := by decide +kernel

theorem fourth_mask : ∀ m : Fin 512, m.val.testBit 0 = true → m.val.testBit 1 = true →
    m.val.testBit 2 = true → m.val.testBit 8 = true →
    m.val &&& 263 = 263 := by decide +kernel

theorem fifth_mask : ∀ m : Fin 512, m.val.testBit 8 = true →
    m.val &&& 256 = 256 := by decide +kernel

theorem front_size (ctx : Faced p) (full : intact p.board) (supply : Placement p.board)
    (stuck : ¬mobile p) : 34 ≤ five (occupiedCount p.board) := by
  have rules := movement_rules supply full
  have blocks := blocked ctx full (no_enemy_major supply full) stuck
  have bottom := bottom_row ctx full supply stuck
  have head : ∀ x, x < 3 → (mask p.board x).val &&& 271 = 271 := by
    intro x hx
    apply first_masks
    · rw [read_mask (by decide)]
      exact starts_full ctx full supply stuck (by omega) (.inl (by decide))
    · rw [read_mask (by decide)]
      exact starts_full ctx full supply stuck (by omega) (.inl (by decide))
    · rw [read_mask (by decide)]
      exact starts_full ctx full supply stuck (by omega) (.inl (by decide))
    · rw [read_mask (by decide)]
      exact starts_full ctx full supply stuck (by omega) (.inr ⟨hx,rfl⟩)
    rw [read_mask (by decide)]
    exact bottom x (by omega)
  have middle : (mask p.board 3).val &&& 263 = 263 := by
    apply fourth_mask
    · rw [read_mask (by decide)]
      exact starts_full ctx full supply stuck (by decide) (.inl (by decide))
    · rw [read_mask (by decide)]
      exact starts_full ctx full supply stuck (by decide) (.inl (by decide))
    · rw [read_mask (by decide)]
      exact starts_full ctx full supply stuck (by decide) (.inl (by decide))
    rw [read_mask (by decide)]
    exact bottom 3 (by decide)
  have last : (mask p.board 4).val &&& 256 = 256 := by
    apply fifth_mask
    rw [read_mask (by decide)]
    exact bottom 4 (by decide)
  have perFile : ∀ x, x < 5 →
      jumps (mask p.board x) ≤ total p.board x jumper ∧
      fileCharge p.board x ≤ total p.board x longMinor :=
    fun x hx => charges rules blocks hx (supply.single x (by omega))
  have c0 := perFile 0 (by decide)
  have c1 := perFile 1 (by decide)
  have c2 := perFile 2 (by decide)
  have c3 := perFile 3 (by decide)
  have c4 := perFile 4 (by decide)
  have bound := budgets supply full
  simp only [five,amount] at bound
  have n : five (fun x => jumps (mask p.board x)) ≤ 3 := by
    simp only [five]
    omega
  have combined : five (fileCharge p.board) ≤ 7 := by
    unfold five
    omega
  have lower := five_files _ _ _ _ _ (head 0 (by decide)) (head 1 (by decide))
    (head 2 (by decide)) middle last n combined
  simpa only [count_mask,five,occupiedCount] using lower

theorem intact_mobility (ctx : Faced p) (full : intact p.board)
    (supply : Placement p.board) : mobile p := by
  apply Classical.byContradiction
  intro stuck
  have head := front_size ctx full supply stuck
  have tail := tail_size ctx full supply stuck
  have total := supply.men
  unfold nine at total
  omega

theorem after_attack {q : Position} {m : Move} (turn : p.turn = .sente)
    (done : play? p m = some q) (supply : Placement q.board) : admissibleAfter q := by
  have ctx : Faced q := Trace.context ⟨turn,done,supply.kings⟩
  exact ⟨supply.kings,fun full => ⟨no_enemy_major supply full,intact_mobility ctx full supply⟩⟩

/-- Four promoted majors and a promoted knight protect a home-corner king
    through two actual attacks. Every reply is an ordinary board move.
    Placement imposes only restrictions on material, kings and legal squares. -/
theorem two_board_replies (turn : p.turn = .sente) (full : intact p.board)
    (supply : Placement p.board) :
    checked p.board .gote = false ∧
    ∀ m q, play? p m = some q → Placement q.board →
      ∃ s t pr v, play? q (.slide s t pr) = some v ∧
        ∀ attack w, play? v attack = some w → Placement w.board → mobile w := by
  obtain ⟨safe,first⟩ := two_replies turn full (no_enemy_major supply full)
  refine ⟨safe,?_⟩
  intro m q move after
  obtain ⟨s,t,pr,v,reply,second⟩ := first m q move (after_attack turn move after)
  have next : v.turn = .sente := by
    have side := (preserves move).1
    rw [turn] at side
    rw [(preserves reply).1,side]
    rfl
  exact ⟨s,t,pr,v,reply,fun attack w done normal =>
    second attack w done (after_attack next done normal)⟩

end Shogi.Corner
