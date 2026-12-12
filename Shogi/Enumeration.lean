import Shogi.Board

namespace Shogi

theorem legal_candidate {p q : Position} {m : Move} (h : play? p m = some q) :
    m ∈ candidates p := by
  rw [candidates, List.mem_append]
  cases m with
  | slide a b promote =>
    left
    refine List.mem_flatMap.mpr ⟨a, List.mem_finRange _, ?_⟩
    change slide? p a b promote = some q at h
    unfold slide? at h
    cases ha : p.board.get a with
    | none => simp [ha] at h
    | some piece =>
      simp only [ha] at h
      have valid := (Option.ite_none_right_eq_some.mp h).1
      simp only [Bool.and_eq_true, beq_iff_eq] at valid
      have hturn := valid.1.1.1.1
      simp only [slidesFrom, ha, Option.any_some, hturn, beq_self_eq_true, ite_true]
      refine List.mem_flatMap.mpr ⟨b, List.mem_finRange _, ?_⟩
      cases promote <;> simp
  | drop k b =>
    right
    change drop? p k b = some q at h
    unfold drop? at h
    have valid := (Option.ite_none_right_eq_some.mp h).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    have hcount := valid.1.1.1.1.1
    have hk : k ∈ droppable := by
      cases k <;> first | decide | simp [countInHand] at hcount
    refine List.mem_flatMap.mpr ⟨k, hk, ?_⟩
    simp [dropsOf, hcount, squares, List.mem_finRange]

theorem continuation_iff (p q : Position) (m : Move) :
    (m, q) ∈ continuations p ↔ play? p m = some q := by
  simp only [continuations, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, h, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨m, legal_candidate h, q, h, rfl, rfl⟩

private theorem unique_flatMap {α β : Type} (l : List α) (f : α → List β)
    (distinct : l.Nodup) (unique : ∀ a, (f a).Nodup)
    (key : ∀ a b x, x ∈ f a → x ∈ f b → a = b) : (l.flatMap f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨fun a _ => unique a, List.Pairwise.imp (R := (· ≠ ·)) ?_ distinct⟩
  intro a b ne x hx y hy eq
  subst y
  exact ne (key a b x hx hy)

private theorem from_source {p : Position} {m : Move} {a : Square} (h : m ∈ slidesFrom p a) :
    ∃ b promote, m = .slide a b promote := by
  unfold slidesFrom at h
  split at h
  · obtain ⟨b, _, hm⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨b, false, rfl⟩
    · exact ⟨b, true, rfl⟩
  · contradiction

private theorem from_hand {p : Position} {m : Move} {k : Kind} (h : m ∈ dropsOf p k) :
    ∃ b, m = .drop k b := by
  unfold dropsOf at h
  split at h
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    exact ⟨b, rfl⟩
  · contradiction

theorem candidates_unique (p : Position) : (candidates p).Nodup := by
  rw [candidates, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · apply unique_flatMap _ _ (List.nodup_finRange 81)
    · intro a
      unfold slidesFrom
      split
      · apply unique_flatMap _ _ (List.nodup_finRange 81)
        · intro b
          simp
        · intro b c x hb hc
          simp at hb hc
          rcases hb with rfl | rfl <;> simp_all
      · simp
    · intro a b x ha hb
      obtain ⟨_, _, rfl⟩ := from_source ha
      obtain ⟨_, _, eq⟩ := from_source hb
      exact (Move.slide.inj eq).1
  · apply unique_flatMap _ _ (by decide : droppable.Nodup)
    · intro k
      unfold dropsOf
      split
      · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact List.Pairwise.imp (R := (· ≠ ·))
          (fun ne eq => ne (Move.drop.inj eq).2) (List.nodup_finRange 81)
      · simp
    · intro a b x ha hb
      obtain ⟨_, rfl⟩ := from_hand ha
      obtain ⟨_, eq⟩ := from_hand hb
      exact (Move.drop.inj eq).1
  · intro a ha b hb
    obtain ⟨_, _, hs⟩ := List.mem_flatMap.mp ha
    obtain ⟨_, _, hd⟩ := List.mem_flatMap.mp hb
    obtain ⟨_, _, rfl⟩ := from_source hs
    obtain ⟨_, rfl⟩ := from_hand hd
    simp

theorem continuations_unique (p : Position) : ((continuations p).map Prod.fst).Nodup := by
  rw [continuations, List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_filterMap]
  apply List.Pairwise.imp (R := (· ≠ ·)) _ (candidates_unique p)
  intro a b ne x hx y hy
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hy
  exact ne

end Shogi
