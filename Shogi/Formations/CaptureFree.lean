import Shogi.Formations

/-!
Six moves suffice if both players refrain from captures during setup.
All nine pawn files remain. One bishop and two knights are reserved,
so the same counting argument still forces five full files.
-/

namespace Shogi.Formations.CaptureFree

-- 4i4h 1c1d 7i6h 2c2d 5i4i 3c3d 6i5h 4c4d 2h3h 5c5d 6h5i
def firstLine : List Move :=
  [.slide 77 68 false, .slide 26 35 false, .slide 74 66 false, .slide 25 34 false,
   .slide 76 77 false, .slide 24 33 false, .slide 75 67 false, .slide 23 32 false,
   .slide 70 69 false, .slide 22 31 false, .slide 66 76 false]

-- 9g9f 6a6b 8g8f 3a4b 7g7f 5a6a 6g6f 4a5b 5g5f 8b7b 4g4f 4b5a
def secondLine : List Move :=
  [.slide 54 45 false, .slide 3 12 false, .slide 55 46 false, .slide 6 14 false,
   .slide 56 47 false, .slide 4 3 false, .slide 57 48 false, .slide 5 13 false,
   .slide 58 49 false, .slide 10 11 false, .slide 59 50 false, .slide 14 4 false]

def first : Plan := ⟨.sente, 77, [77,78,76,69,68,67,60,58,61,57,59],
  [⟨69,78,.rook⟩, ⟨67,76,.gold⟩, ⟨67,68,.gold⟩, ⟨68,69,.gold⟩,
   ⟨68,67,.gold⟩, ⟨68,60,.gold⟩, ⟨68,58,.gold⟩]⟩

def second : Plan := ⟨.gote, 3, [3,2,4,11,12,13,20,22,19,23,21],
  [⟨11,2,.rook⟩, ⟨13,4,.gold⟩, ⟨13,12,.gold⟩, ⟨12,11,.gold⟩,
   ⟨12,13,.gold⟩, ⟨12,20,.gold⟩, ⟨12,22,.gold⟩]⟩

def firstFiles : Files := ⟨[77,78,76,69,68,67],
  [56,47,38,29,20,11,2] :: senteFiles.columns, [73,79,64]⟩

def secondFiles : Files := ⟨[3,2,4,11,12,13],
  [24,33,42,51,60,69,78] :: goteFiles.columns, [1,7,16]⟩

/-- A capture leaves the corresponding piece in hand after that ply.
    Checking every recorded position excludes captures even if a piece
    could be dropped again later. -/
def emptyHands (h : History) : Prop :=
  ∀ p ∈ h.now :: h.past, p.hands = Vector.replicate 14 0

def certificate (rules : Rules) (plan : Plan) (f : Files) (line : List Move) : Bool :=
  (follow rules start line).any fun h =>
    h.now.turn.other == plan.side && plan.marked h.now.board && f.ready h.now.board plan.side &&
    (h.now :: h.past).all (fun p => p.hands == Vector.replicate 14 0)

theorem from_certificate {rules : Rules} {plan : Plan} {f : Files} {line : List Move}
    (valid : plan.valid = true) (layout : f.geometry plan)
    (played : certificate rules plan f line = true) :
    ∃ h, OnPath rules h ∧ h.past.length = line.length ∧ h.now.turn.other = plan.side ∧
      emptyHands h ∧ protects plan.side h.now.board := by
  simp only [certificate,Option.any_eq_true,Plan.marked_iff,Files.ready_iff,
    Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at played
  obtain ⟨h,done,⟨⟨turn,marks⟩,spots⟩,empty⟩ := played
  obtain ⟨path,count⟩ := follow_sound .start done
  exact ⟨h,path,by simpa [start] using count,turn,empty,protection valid layout marks spots⟩

set_option maxHeartbeats 4000000 in
theorem first_valid : first.valid = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem second_valid : second.valid = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem first_layout : firstFiles.geometry first := by unfold Files.geometry; decide +kernel

set_option maxHeartbeats 4000000 in
theorem second_layout : secondFiles.geometry second := by unfold Files.geometry; decide +kernel

set_option maxHeartbeats 4000000 in
theorem first_plays (rules : Rules) : certificate rules first firstFiles firstLine = true := by
  cases rules <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem second_plays (rules : Rules) : certificate rules second secondFiles secondLine = true := by
  cases rules <;> decide +kernel

theorem six_turns_suffice (rules : Rules) (s : Side) :
    ∃ h, OnPath rules h ∧ h.past.length = (if s == .sente then 11 else 12) ∧
      h.now.turn.other = s ∧ emptyHands h ∧ protects s h.now.board := by
  cases s with
  | sente => exact from_certificate first_valid first_layout (first_plays rules)
  | gote => exact from_certificate second_valid second_layout (second_plays rules)

end Shogi.Formations.CaptureFree
