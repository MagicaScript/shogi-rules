import Shogi.Formations.Corner.Free.Transfer

/-!
The reply table. Two exceptional repeated targets use the actual
attack origins and are treated separately.
-/
namespace Shogi.Corner.Free
open Formations

def grid (a b c d e v : Mark) : Frame := fun x =>
  if x == 1 then a else if x == 9 then b else if x == 10 then c else
  if x == 19 then d else if x == 11 then e else if x == 18 then v else .any

inductive Branch where
  | firstA | firstD | protectedD | departure | ordinary | advanced
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

def Branch.frame : Branch → Frame
  | .firstA => grid .dragon .knight .dragon .guard .blank .any
  | .firstD => grid .guard .knight .dragon .dragon .blank .any
  | .protectedD => grid .guard .knight .dragon .dragon .blank .ally
  | .departure => grid .guard .knight .dragon .guard .blank .ally
  | .ordinary => grid .guard .ally .guard .blank .guard .any
  | .advanced => grid .guard .blank .guard .calm .guard .knight

/-- Two repeated attacks use their previous origins. The other two
    exclusions fail because the arrival or its sources are unavailable. -/
def exceptional (j : Branch) (z : Square) (quiet : Bool) : Bool :=
  ((j == .firstA || j == .departure) && z == 1) ||
    (j == .firstD && z == 19 && !quiet) || (j == .advanced && z == 19)

def choice (j : Branch) (z : Square) (quiet : Bool) : Step :=
  match j with
  | .advanced =>
    if z == 1 || z == 10 then (11,z)
    else if z == 11 then (1,z) else if z == 18 then (10,z) else (18,9)
  | .ordinary =>
    if z == 1 || z == 10 then (11,z)
    else if z == 9 || z == 11 then (1,z) else (11,19)
  | _ =>
    if z == 19 && quiet then (1,11)
    else if z == 1 || z == 19 then (10,z)
    else if z == 9 || z == 10 then (1,z) else (19,11)

def noRays : Rays := ⟨false,false⟩

/-- Try recaptures first, then moves into the vacancies or onto the
    neighboring file square to renew the lance barrier. -/
def lastOptions (z : Square) : List Step :=
  let direct := if z ∈ sites then ([1,10,19,11,9,18] : List Square).map (·,z) else []
  direct ++ [(11,19),(19,11),(11,1),(10,11),(1,11),(10,1),(19,10),(18,9),(11,10),(1,9)]

def ready (f : Frame) (r : Rays) : Bool :=
  zones.all fun z => (lastOptions z).any fun a => verified (struck f z false) r z true a

def canPlay (j : Branch) (z : Square) (quiet : Bool) : Bool :=
  let f := struck j.frame z quiet
  let a := choice j z quiet
  let allowB := j != .ordinary
  verified f noRays z allowB a &&
    ready (moved f a.1 a.2) (raysAfter noRays z a.2 allowB)

def routes (j : Branch) : Bool :=
  zones.all fun z => [false,true].all fun quiet => exceptional j z quiet || canPlay j z quiet

set_option maxHeartbeats 10000000 in
theorem all_routes (j : Branch) : routes j = true := by
  cases j <;> decide +kernel

end Shogi.Corner.Free
