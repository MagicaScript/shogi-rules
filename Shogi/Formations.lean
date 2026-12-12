import Shogi.Formations.Counting

/-!
Two four-turn formations from the standard start. A completion may replace
the attacking army and put additional friendly pieces anywhere. Captures
are allowed during setup. The final theorem covers local moves and drops.
-/

namespace Shogi.Formations

def senteFiles : Files := ⟨[76,75,77,68,67,66],
  [[54,45,36,27,18,9,0],
   [55,46,37,28,19,10,1],
   [57,48,39,30,21,12,3],
   [58,49,40,31,22,13,4],
   [59,50,41,32,23,14,5],
   [60,51,42,33,24,15,6],
   [61,52,43,34,25,16,7],
   [62,53,44,35,26,17,8]], [73,79,56,67]⟩

def goteFiles : Files := ⟨[4,3,5,12,13,14],
  [[18,27,36,45,54,63,72],
   [19,28,37,46,55,64,73],
   [20,29,38,47,56,65,74],
   [21,30,39,48,57,66,75],
   [22,31,40,49,58,67,76],
   [23,32,41,50,59,68,77],
   [25,34,43,52,61,70,79],
   [26,35,44,53,62,71,80]], [1,7,13,14]⟩

/-- Only the friendly men in the recorded position must remain in place. -/
def extendsSide (s : Side) (a b : Board) : Prop :=
  ∀ x r, a.get x = some r → r.side = s → b.get x = some r

theorem more_held {s : Side} {a b : Board} {fixed : List Square}
    (agrees : extendsSide s a b) (before : held a s fixed) : held b s fixed := by
  intro x hx
  obtain ⟨p,hp,side⟩ := before x hx
  exact ⟨p,agrees x p hp side,side⟩

theorem more_plan {plan : Plan} {a b : Board} (agrees : extendsSide plan.side a b)
    (normal : ordinaryKings b) (before : plan.present a) : plan.present b := by
  obtain ⟨king,heldRing,heldSupport,pieces⟩ := before
  have royal : a.get plan.king = some ⟨plan.side,.king,false⟩ :=
    beq_iff_eq.mp (List.find?_eq_some_iff_append.mp king).1
  exact ⟨normal _ _ (agrees plan.king _ royal rfl) rfl, more_held agrees heldRing,
    more_held agrees heldSupport, fun r hr => agrees r.src _ (pieces r hr) rfl⟩

theorem more_files {f : Files} {s : Side} {a b : Board} (agrees : extendsSide s a b)
    (before : f.filled a s) : f.filled b s := by
  constructor
  · intro x hx
    obtain ⟨specialBefore,friendBefore⟩ := before.1 x hx
    simp [friend,Option.any_eq_true] at friendBefore
    obtain ⟨r,cell,side⟩ := friendBefore
    have after := agrees x r cell side
    simp [special,cell] at specialBefore
    simp [special,friend,after,side,specialBefore]
  · intro l hl x hx
    have own := before.2 l hl x hx
    simp [friend,Option.any_eq_true] at own
    obtain ⟨r,cell,side⟩ := own
    simp [friend,agrees x r cell side,side]

def Files.ready (f : Files) (b : Board) (s : Side) : Bool :=
  f.reserved.all (fun x => special b x && friend b s x) &&
    f.columns.all (fun l => l.head?.all (friend b s))

theorem Files.ready_iff (f : Files) (b : Board) (s : Side) :
    f.ready b s = true ↔ f.filled b s := by
  simp [Files.ready, Files.filled, reaches, List.all_eq_true, Option.all_eq_true]

def replayed (rules : Rules) (plan : Plan) (f : Files) (line : List Move) : Bool :=
  (follow rules start line).any fun h =>
    h.now.turn.other == plan.side && plan.marked h.now.board && f.ready h.now.board plan.side

/-- All completions matching the defender's board pieces start safe.
    Every legal enemy move then leaves an ordinary board reply. -/
def protects (s : Side) (b : Board) : Prop :=
  ∀ p : Position, p.turn.other = s → ordinaryKings p.board → stock p.board →
    extendsSide s b p.board → checked p.board s = false ∧
      ∀ m q, play? p m = some q → ordinaryKings q.board →
        ∃ x y promote, (play? q (.slide x y promote)).isSome = true

theorem protection {plan : Plan} {f : Files} {b : Board}
    (valid : plan.valid = true) (layout : f.geometry plan)
    (marks : plan.present b) (spots : f.filled b plan.side) :
    protects plan.side b := by
  intro p side kings material agrees
  have covered := more_plan agrees kings marks
  exact ⟨Plan.initially_safe valid covered, fun _ _ move normal =>
    Files.reply valid covered layout (more_files agrees spots) material side move normal⟩

theorem from_plan {rules : Rules} {plan : Plan} {f : Files} {line : List Move}
    (valid : plan.valid = true) (layout : f.geometry plan)
    (played : replayed rules plan f line = true) :
    ∃ h, OnPath rules h ∧ h.past.length = line.length ∧
      h.now.turn.other = plan.side ∧ protects plan.side h.now.board := by
  simp [replayed,Option.any_eq_true,Plan.marked_iff,Files.ready_iff] at played
  obtain ⟨h,done,⟨turn,marks⟩,spots⟩ := played
  obtain ⟨path,count⟩ := follow_sound .start done
  exact ⟨h,path,by simpa [start] using count,turn,protection valid layout marks spots⟩

set_option maxHeartbeats 3000000 in
theorem sente_valid : sente.valid = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem gote_valid : gote.valid = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem sente_layout : senteFiles.geometry sente := by unfold Files.geometry; decide +kernel

set_option maxHeartbeats 3000000 in
theorem gote_layout : goteFiles.geometry gote := by unfold Files.geometry; decide +kernel

set_option maxHeartbeats 3000000 in
theorem sente_arrives (rules : Rules) : replayed rules sente senteFiles senteLine = true := by
  cases rules <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem gote_arrives (rules : Rules) : replayed rules gote goteFiles goteLine = true := by
  cases rules <;> decide +kernel

/-- The setup games are cooperative. The reply guarantee is universal. -/
theorem four_turns_suffice (rules : Rules) (s : Side) :
    ∃ h, OnPath rules h ∧ h.past.length = (if s == .sente then 7 else 8) ∧
      h.now.turn.other = s ∧ protects s h.now.board := by
  cases s with
  | sente => exact from_plan sente_valid sente_layout (sente_arrives rules)
  | gote => exact from_plan gote_valid gote_layout (gote_arrives rules)

end Shogi.Formations
