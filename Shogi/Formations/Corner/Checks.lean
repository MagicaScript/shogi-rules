import Shogi.Formations.Corner.Checks.Sources

namespace Shogi.Corner.Three
open Formations

variable {b : Board} {p q p₁ q₁ p₂ q₂ : Position} {m m₁ m₂ : Move} {f : Pattern}
  {s t x : Square}

theorem occupied_targets (on : t ∈ repeated) :
    (start t).isSome = true ∧ (start 19).isSome = true ∧
    (afterOne t t).isSome = true ∧ (afterOne t 19).isSome = true ∧
    (afterTwo t t t).isSome = true ∧ (afterTwo t t 19).isSome = true := by
  simp [repeated] at on
  rcases on with rfl | rfl <;> decide +kernel

theorem remains_open (done : play? p m = some q) (atT : landing m = t)
    (on : t ∈ repeated) (src : x ∈ origins t) (vacant : p.board.get x = none) :
    q.board.get x = none := by
  apply arrival_preserves_empty done vacant
  rw [atT]
  simp [repeated] at on
  rcases on with rfl|rfl <;> simp [origins] at src <;> grind

theorem three_origins {i j k : Square} (on : t ∈ repeated)
    (a : i ∈ origins t) (c : j ∈ origins t) (d : k ∈ origins t)
    (ac : i ≠ j) (ad : i ≠ k) (cd : j ≠ k) :
    t = 1 ∧ ∀ v ∈ origins 1, v = i ∨ v = j ∨ v = k := by
  simp [repeated] at on
  rcases on with rfl | rfl <;> simp [origins] at a c d ⊢ <;> grind

theorem exhausted {s₁ s₂ : Square} (on : t ∈ repeated)
    (initial : Match p.board start) (ordinary : noAttackingMajor p.board)
    (tr : Trace p q m) (hit : landing m = t) (check : checked q.board .gote = true)
    (reply : play? q (.slide s₁ t false) = some p₁)
    (first : Match p₁.board (afterOne t)) (small : noAttackingMajor p₁.board)
    (tr₁ : Trace p₁ q₁ m₁) (hit₁ : landing m₁ = t) (check₁ : checked q₁.board .gote = true)
    (reply₁ : play? q₁ (.slide s₂ t false) = some p₂)
    (second : Match p₂.board (afterTwo t t)) (minor : noAttackingMajor p₂.board)
    (tr₂ : Trace p₂ q₂ m₂) (hit₂ : landing m₂ = t) (check₂ : t = 19 → checked q₂.board .gote = true) :
    mobile q₂ := by
  obtain ⟨r0,d0,r1,d1,r2,d2⟩ := occupied_targets on
  obtain ⟨a,aIn,_,e0⟩ := departure initial tr ordinary hit on r0 d0 (fun _ => check)
  obtain ⟨c,cIn,occupied,e1⟩ := departure first tr₁ small hit₁ on r1 d1 (fun _ => check₁)
  obtain ⟨d,dIn,atD,e2⟩ := departure second tr₂ minor hit₂ on r2 d2 check₂
  have a1 := remains_open reply rfl on aIn e0
  have a2 := remains_open tr₁.done hit₁ on aIn a1
  have a3 := remains_open reply₁ rfl on aIn a2
  have a4 := remains_open tr₂.done hit₂ on aIn a3
  have c1 := remains_open reply₁ rfl on cIn e1
  have c2 := remains_open tr₂.done hit₂ on cIn c1
  have ac : a ≠ c := by intro equal; exact occupied (equal ▸ a1)
  have ad : a ≠ d := by intro equal; exact atD (equal ▸ a3)
  have cd : c ≠ d := by intro equal; exact atD (equal ▸ c1)
  obtain ⟨rfl,cover⟩ := three_origins on aIn cIn dIn ac ad cd
  apply last_king_step second tr₂ minor hit₂
  intro v hv
  rcases cover v hv with rfl | rfl | rfl
  · exact a4
  · exact c2
  exact e2

/-- After two consecutive checks, even a quiet third move admits
    a board reply. The first two defense moves use only the targets. -/
theorem two_checks_then_any (turn : p.turn = .sente) (initial : Match p.board start)
    (ordinary : noAttackingMajor p.board) :
    checked p.board .gote = false ∧
    ∀ m q, play? p m = some q → ordinaryKings q.board → checked q.board .gote = true →
      ∃ p₁, play? q (.slide (firstFrom (landing m)) (landing m) false) = some p₁ ∧
      ∀ m₁ q₁, play? p₁ m₁ = some q₁ → ordinaryKings q₁.board → checked q₁.board .gote = true →
        ∃ p₂, play? q₁ (.slide (secondFrom (landing m) (landing m₁)) (landing m₁) false) = some p₂ ∧
        ∀ m₂ q₂, play? p₂ m₂ = some q₂ → ordinaryKings q₂.board → mobile q₂ := by
  have firstCover : closed start = true := by decide
  have safe := safe_when initial firstCover initial.royal
    (fun _ on => initial.cells _ (contact_letter on))
  refine ⟨safe,?_⟩
  intro m q done kings check
  have tr : Trace p q m := ⟨turn,done,kings⟩
  have on := direct initial tr firstCover check
  obtain ⟨p₁,reply,next,h₁,small⟩ := restore initial tr ordinary (contact_letter on) (first_step on).1
  change Match p₁.board (afterOne (landing m)) at h₁
  refine ⟨p₁,reply,?_⟩
  intro m₁ q₁ done₁ kings₁ check₁
  have tr₁ : Trace p₁ q₁ m₁ := ⟨next,done₁,kings₁⟩
  have on₁ := direct h₁ tr₁ (first_step on).2 check₁
  obtain ⟨p₂,reply₁,next₁,h₂,minor⟩ := restore h₁ tr₁ small (contact_letter on₁) (second_step on on₁).1
  change Match p₂.board (afterTwo (landing m) (landing m₁)) at h₂
  refine ⟨p₂,reply₁,?_⟩
  intro m₂ q₂ done₂ kings₂
  have tr₂ : Trace p₂ q₂ m₂ := ⟨next₁,done₂,kings₂⟩
  by_cases on₂ : landing m₂ ∈ letters
  case neg => exact outside_reply on on₁ h₂ tr₂ minor on₂
  by_cases rare : landing m = landing m₁ ∧ landing m = landing m₂ ∧ landing m ∈ repeated
  · obtain ⟨same,again,repeatAt⟩ := rare
    rw [←same] at reply₁ h₂
    by_cases finalCheck : landing m = 19 → checked q₂.board .gote = true
    · exact exhausted repeatAt initial ordinary tr rfl check reply h₁ small
        tr₁ same.symm check₁ reply₁ h₂ minor tr₂ again.symm finalCheck
    have atD : landing m = 19 := Classical.byContradiction fun ne =>
      finalCheck (fun h => (ne h).elim)
    rw [atD] at h₂
    exact quiet_d h₂ tr₂ minor (again.symm.trans atD) (fun yes => finalCheck (fun _ => yes))
  obtain ⟨s,step⟩ := third_step on on₁ on₂ rare
  obtain ⟨v,played,_⟩ := restore h₂ tr₂ minor on₂ step
  exact ⟨s,_,false,v,played⟩

theorem start_iff (board : Board) : Match board start ↔
    board.get 0 = some king ∧ board.get 1 = some horse ∧ board.get 9 = some knight ∧
    board.get 10 = some dragon ∧ board.get 19 = some horse ∧ board.get 11 = some dragon := by
  constructor
  · intro h
    exact ⟨h.royal,h.cells 1 (by decide),h.cells 9 (by decide),h.cells 10 (by decide),
      h.cells 19 (by decide),h.cells 11 (by decide)⟩
  · rintro ⟨root,a,b,c,d,e⟩
    refine ⟨root,?_,by decide⟩
    intro i hi
    simp [letters] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e

theorem Match.intact_start (h : Match b start) : intact b := by
  obtain ⟨root,a,kn,c,d,e⟩ := (start_iff b).mp h
  refine (intact_iff b).mpr ⟨root,kn,?_⟩
  intro i hi
  simp at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact ⟨_,a,rfl,by simp [major,horse]⟩
  · exact ⟨_,c,rfl,by simp [major,dragon]⟩
  · exact ⟨_,d,rfl,by simp [major,horse]⟩
  · exact ⟨_,e,rfl,by simp [major,dragon]⟩

theorem Match.prepared_after_one {u : Square} (h : Match b (afterOne u)) (on : u ∈ contacts) :
    prepared b := by
  have arm : firstFrom u ∈ guards := (guard_facts (first_step on).1).1
  refine .inr ⟨firstFrom u,h.royal,by simp [holes,arm],?_,?_⟩
  · intro i eq
    simp at eq
    subst i
    rw [h.cells _ (guard_letter arm)]
    simp [afterOne,shift,(guard_facts (first_step on).1).2.1]
  intro i hi keep
  rw [h.cells i hi]
  suffices ∀ x ∈ contacts, ∀ y ∈ letters, some (firstFrom x) ≠ some y →
      ∃ r, afterOne x y = some r ∧ r.side = .gote ∧ (y ∈ guards → major r) from
    this u on i hi keep
  intro x hx y hy
  simp [contacts] at hx
  simp [letters] at hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl <;>
    simp [afterOne,shift,firstFrom,start,major,horse,dragon,knight,guards]

/-- A single policy gives two replies against arbitrary attacks, with
    a third against every continuation when both early attacks checked. -/
theorem combined_replies (turn : p.turn = .sente) (initial : Match p.board start)
    (supply : Placement p.board) :
    checked p.board .gote = false ∧
    ∀ m q, play? p m = some q → Placement q.board →
      ∃ s t pr p₁, play? q (.slide s t pr) = some p₁ ∧
      ∀ m₁ q₁, play? p₁ m₁ = some q₁ → Placement q₁.board →
        ∃ s₁ t₁ pr₁ p₂, play? q₁ (.slide s₁ t₁ pr₁) = some p₂ ∧
        (checked q.board .gote = true → checked q₁.board .gote = true →
          ∀ m₂ q₂, play? p₂ m₂ = some q₂ → ordinaryKings q₂.board → mobile q₂) := by
  have ordinary := no_enemy_major supply initial.intact_start
  obtain ⟨safe,early⟩ := two_checks_then_any turn initial ordinary
  refine ⟨safe,?_⟩
  intro m q done norm
  by_cases check : checked q.board .gote = true
  case neg =>
    obtain ⟨s,t,pr,p₁,played,next⟩ :=
      (two_board_replies turn initial.intact_start supply).2 m q done norm
    refine ⟨s,t,pr,p₁,played,?_⟩
    intro m₁ q₁ done₁ norm₁
    obtain ⟨s₁,t₁,pr₁,p₂,played₁⟩ := next m₁ q₁ done₁ norm₁
    exact ⟨s₁,t₁,pr₁,p₂,played₁,fun h => (check h).elim⟩
  obtain ⟨p₁,played,next⟩ := early m q done norm.kings check
  refine ⟨_,_,false,p₁,played,?_⟩
  intro m₁ q₁ done₁ norm₁
  by_cases check₁ : checked q₁.board .gote = true
  · obtain ⟨p₂,played₁,last⟩ := next m₁ q₁ done₁ norm₁.kings check₁
    exact ⟨_,_,false,p₂,played₁,fun _ _ => last⟩
  have tr : Trace p q m := ⟨turn,done,norm.kings⟩
  have on := direct initial tr (by decide) check
  obtain ⟨p',used,turn',shape,small⟩ :=
    restore initial tr ordinary (contact_letter on) (first_step on).1
  have same := Option.some.inj (used.symm.trans played)
  subst p'
  change Match p₁.board (afterOne (landing m)) at shape
  obtain ⟨s₁,t₁,pr₁,p₂,played₁⟩ := second_reply turn' (shape.prepared_after_one on)
    small done₁ (after_attack turn' done₁ norm₁)
  exact ⟨s₁,t₁,pr₁,p₂,played₁,fun _ h => (check₁ h).elim⟩

end Shogi.Corner.Three
