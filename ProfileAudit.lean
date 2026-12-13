import Shogi.Board

/-!
Finite checks for blocked layouts and interior mating patterns. Every "any" cell has to resist
all eight unit steps and both possible forward knight jumps.
Only the first step matters for a sliding piece in a fully blocked diagram.
-/

namespace ProfileAudit

abbrev Point := Nat × Nat
abbrev Roof := Array Nat

def squares : List Point :=
  (List.range 9).flatMap fun x => (List.range 9).map fun y => (x,y)

def distance (x y : Nat) : Nat := x-y+(y-x)

def nearby (p q : Point) : Bool :=
  distance p.1 q.1 ≤ 1 && distance p.2 q.2 ≤ 1

inductive Role where
  | any | goldOrKnight | forwardOrKnight | knight | pawn | silver
  deriving BEq, Repr

abbrev Layout := List (Point × Role)

def reaches (p : Point) (unit : Role) (q : Point) : Bool :=
  let dx := distance p.1 q.1
  let jump := dx == 1 && q.2 == p.2+2
  let forward := p.1 == q.1 && q.2 == p.2+1
  let gold := nearby p q && (dx == 0 || q.2 ≥ p.2)
  match unit with
  | .any => nearby p q || jump
  | .goldOrKnight => gold || jump
  | .forwardOrKnight => forward || jump
  | .knight => jump
  | .pawn => forward
  | .silver => forward || (dx == 1 && distance p.2 q.2 == 1)

def occupied (h : Roof) (p : Point) : Bool := h[p.1]! + p.2 ≥ 9

def candidates : Array (List Point) :=
  squares.toArray.map fun p => squares.filter (reaches p .any)

def blocked (h : Roof) (p : Point) (unit : Role) : Bool :=
  occupied h p && candidates[9*p.1+p.2]!.all (fun q => !reaches p unit q || occupied h q)

def boundarySize (h : Roof) (i : Nat) : Nat :=
  let a := if i == 0 then 9 else h[i-1]!
  let b := if i == 8 then 9 else h[i+1]!
  max 1 (h[i]! - min a b)

def boundary (h : Roof) (p : Point) : Bool :=
  occupied h p && p.2+h[p.1]! < 9 + boundarySize h p.1

def retained (h : Roof) (ordinary : Layout) (z : Option (Point × Role)) : Layout :=
  match z with
  | some (p,unit) => if occupied h p then (p,unit)::ordinary else ordinary
  | none => ordinary

def checkRemoval (h : Roof) (king z : Point) : Bool :=
  let start := (z.1, if z.2 == 0 then 1 else z.2-1)
  !occupied h start && !nearby king start && !nearby king z &&
    squares.any fun (a,b) =>
      b ≤ 1 && b != z.2 && distance a z.1 ≥ 2 && distance a z.1 != distance b z.2

/-- The material argument in ReplyMinimum.md supplies these bounds.
    Extra lances pay for boundary cells beyond the first in a file.
    A saved lance must be replaced by an explicitly blocked boundary man. -/
structure Budget where
  extraLances : Nat := 0
  spareSilvers : Nat := 0
  knightFiles : List Nat := []
  savedLance : Option Point := none

def fits (h : Roof) (king : Point) (ordinary : Layout) (z : Option (Point × Role))
    (supply : Budget) : Bool := Id.run do
  if h.size != 9 || h.any (fun a => a == 0 || a > 7) then return false
  let area := h.toList.sum
  if area > 39 then return false
  if let some (p,_) := z then
    if !occupied h p && (area > 37 || !checkRemoval h king p) then return false
  let friendly := retained h ordinary z
  if !decide (friendly.map Prod.fst).Nodup then return false
  if !friendly.all (fun (p,k) => blocked h p k) then return false
  if let some p := supply.savedLance then
    if !boundary h p || !(friendly.map Prod.fst).contains p then return false
  let mut extra := 0
  let mut silvers := 0
  let mut seats := 0
  for p in squares do
    let (x,y) := p
    if y == 0 then extra := extra + (boundarySize h x - 1)
    if !occupied h p then continue
    if (friendly.map Prod.fst).contains p then
      if boundary h p && some p != supply.savedLance then
        -- A second fixed boundary knight can only reduce material use.
        if !friendly.contains (p,.knight) then return false
    else if boundary h p then
      if h[x]! == 1 then
        if !blocked h p .silver then return false
        silvers := silvers+1
      else
        if y > 7 || !blocked h p .pawn then return false
        if supply.knightFiles.contains x && (y > 6 || !blocked h p .knight) then return false
    else
      if !blocked h p .goldOrKnight then return false
      if y == 8 && blocked h p .any then seats := seats+1
  return extra ≤ supply.extraLances && silvers ≤ supply.spareSilvers && seats ≥ 4

def roof (digits : String) : Roof := (digits.toList.map fun c => c.toNat - 48).toArray

/-- In the second case all silvers and major pieces are committed.
    The two knight sources replace the two upper diagonal neighbors. -/
def base (king : Point) (rare : Bool := false) : Layout :=
  (squares.filter fun p =>
    let side := distance king.1 p.1 == 1
    if rare && side then (p.2 == king.2 || p.2 == king.2+1 || p.2 == king.2+2)
    else nearby king p).map fun p => (p,.any)

def verify (king : Point) (layout : Layout) (profiles : List String)
    (z : Option (Point × Role) := none) (budget : Budget := {}) : IO Unit := do
  unless profiles.any (fun h => fits (roof h) king layout z budget) do
    throw (IO.userError s!"No blocked profile at {king} for {repr layout} {repr z} in {profiles}")

def ordinaryInterior : IO Unit := do
  for ((x,y),a,b) in [((1,5),"666622222","666632121"), ((2,5),"666662222","666663212"),
        ((1,6),"555552222","555552222"), ((2,6),"555552222","555552222"),
        ((3,6),"255555432","255555432"), ((4,6),"235555532","235555532")] do
    let k := (x,y)
    for rare in [false,true] do
      let ring := base k rare
      verify k ring [a] none { extraLances := 3 }
      if !rare then
        verify k ring [b] none { extraLances := 2, spareSilvers := 2 }

def sides : IO Unit := do
  for y in [5,6] do
    let k := (0,y)
    let ring := base k
    let profiles := if y == 5 then ["666333333","666642222","776322222","777432222"]
                    else ["555333333","666642222","555222222"]
    for z in squares do
      if nearby k z then continue
      if z == (1,y+2) then
        verify k ring [if y == 5 then "666543222" else "555432222"] (some (z,.any))
          { knightFiles := [0,1] }
      else if y == 5 && z == (2,3) then
        verify k ring ["677732222"] (some (z,.any)) { extraLances := 3 }
        verify k ring ["667632222"] (some (z,.goldOrKnight)) { extraLances := 2 }
      else
        verify k ring profiles (some (z,.any)) { extraLances := 2 }

def tenth : IO Unit := do
  let k := (1,6)
  for rare in [false,true] do
    let ring := base k rare
    for z in squares do
      if (ring.map Prod.fst).contains z then continue
      if z != (3,4) then
        verify k ring ["555543333","666543222","555555432","566654322"] (some (z,.any))
      else
        verify k ring ["556664322"] (some (z,.any)) { extraLances := 1 }
        if !rare then
          verify k ring ["555654322"] (some (z,.goldOrKnight))
          let limits := ring.map (fun (p,v) => (p, if p == (2,5) then Role.goldOrKnight else v))
          verify k limits ["555432222"] (some (z,.any))

def scarce : IO Unit := do
  let k := (1,6)
  let ring : Layout := (base k).map (fun (p,v) => (p, if p == k then v else .goldOrKnight))
  let exceptions : List Point := [(1,4),(3,6),(3,5),(3,4),(1,3),(3,3)]
  for z in exceptions do
    let extra := some (z,if z.2 == 3 then Role.knight else .goldOrKnight)
    for i in [0,2] do
      let credit := (i,4)
      verify k ((credit,.silver)::ring) ["565654322"] extra { savedLance := some credit }
    if z.1 == 3 then
      let credit := (1,4)
      verify k ((credit,.silver)::ring) ["656654322"] extra { savedLance := some credit }
    if z == (1,3) then
      verify k ring ["565654322"] extra { savedLance := some z }
  for (z,s) in [((1,4),"555432222"), ((3,4),"555543222"), ((3,5),"555432222")] do
    verify k ring [s] (some (z,.pawn)) { savedLance := some z }
  let silver := (3,5)
  verify k ((silver,.silver)::ring) ["555454322"] (some ((3,6),.pawn)) { savedLance := some silver }
  let limited := ring.map (fun (p,v) => (p, if p == (1,5) then Role.forwardOrKnight else v))
  verify k limited ["545432222"] (some ((1,4),.goldOrKnight)) { savedLance := some (1,5) }

def far : IO Unit := do
  for k in [(0,7),(0,8),(1,8),(2,8),(3,8),(4,8)] do
    let ring := base k
    verify k ring ["444444444"] none { knightFiles := List.range 9 }
    for z in squares do
      if nearby k z then continue
      let h := (Array.range 9).map fun x => if z.2 == 5 && distance z.1 x ≤ 1 then 5 else 4
      unless fits h k ring (some (z,.any)) { knightFiles := List.range 9 } do
        throw (IO.userError s!"Far-rank profile failed at {k} with extra piece {z}")

namespace MatePatterns

open Shogi

abbrev Attackers := List (Point × Piece)
abbrev Options := Point → List Piece

def atCell (p : Point) : Square :=
  if h : 9*p.2+p.1 < 81 then ⟨9*p.2+p.1,h⟩ else panic! "point outside board"

def put (b : Board) (p : Point) (kind : Piece) : Board :=
  let sq := atCell p
  b.set sq.val (some kind) sq.isLt

def occupants (kinds : List Kind) : List Piece :=
  kinds.flatMap fun k => if k.canPromote then [⟨.gote,k,false⟩,⟨.gote,k,true⟩]
    else [⟨.gote,k,false⟩]

def unrestricted := occupants droppable
def limited := occupants [.pawn,.lance,.knight]
def jumping : Piece := ⟨.gote,.knight,false⟩

def dragon : Piece := ⟨.sente,.rook,true⟩
def horse : Piece := ⟨.sente,.bishop,true⟩
def tokin : Piece := ⟨.sente,.pawn,true⟩
def rook : Piece := ⟨.sente,.rook,false⟩
def bishop : Piece := ⟨.sente,.bishop,false⟩
def lance : Piece := ⟨.sente,.lance,false⟩

/-- Occupancy fixes every sliding obstruction. Test possible friendly
    identities separately for their attacks on the enemy king and their
    ability to take the checker. The checker is adjacent and all remaining
    king neighbors are friendly, so there are no other evasions. -/
def geometry (king : Point) (z : Option Point) (enemy : Attackers)
    (src dst : Point) (options : Options) : Bool := Id.run do
  let ring := (base king).map Prod.fst
  let friends := ring ++ z.toList
  if !nearby king dst || king == dst then return false
  if !decide (friends ++ enemy.map Prod.fst).Nodup then return false
  if !(friends ++ enemy.map Prod.fst).all (fun p => ProfileAudit.squares.contains p) then return false
  let mut b : Board := Vector.replicate 81 none
  for p in friends do b := put b p ⟨.gote,.gold,false⟩
  b := put b king ⟨.gote,.king,false⟩
  for (p,k) in enemy do b := put b p k
  if checked b .gote || checked b .sente then return false
  let some hostile := kingSquare b .sente | return false
  let pos : Position := ⟨.sente,b,Vector.replicate 14 0⟩
  let some next := slide? pos (atCell src) (atCell dst) false | return false
  let some checker := next.board.get (atCell dst) | return false
  if !attacks next.board checker (atCell dst) (atCell king) then return false
  if (slide? next (atCell king) (atCell dst) false).isSome then return false
  for p in friends do
    if p == king then continue
    if (options p).isEmpty then return false
    for k in options p do
      if attacks b k (atCell p) hostile then return false
      if p == dst then continue
      if attacks next.board k (atCell p) hostile then return false
      let trial := { next with board := put next.board p k }
      for promote in [false,true] do
        if (slide? trial (atCell p) (atCell dst) promote).isSome then return false
  return true

def nine : IO Unit := do
  let far : Attackers := [((8,0),⟨.sente,.king,false⟩),((7,0),tokin),((7,1),tokin),((8,1),tokin)]
  for (x,y) in [(1,5),(2,5),(1,6),(2,6),(3,6),(4,6)] do
    let king := (x,y)
    let upper := (x,y-1)
    let strong := ((x+2,y),dragon) :: far
    let src := (x+2,y-1)
    let dst := (x+1,y-1)
    let attack := (src,horse) :: strong
    unless geometry king none (((x,y-2),rook)::attack) src dst (fun _ => unrestricted) do
      throw (IO.userError s!"Upper capture failed at {king}")
    unless geometry king none attack src dst
      (fun p => if p == upper then [jumping] else unrestricted) do
      throw (IO.userError s!"Single-rook upper capture failed at {king}")
    let lower := (x+2,y+1)
    unless geometry king none ((lower,tokin)::((x,y+2),lance)::strong) lower (x+1,y+1)
      (fun p => if p == upper then unrestricted.erase jumping else unrestricted) do
      throw (IO.userError s!"Lower capture failed at {king}")

def ten : IO Unit := do
  let king := (1,6)
  let high : Attackers := [((1,4),rook),((3,6),dragon),((3,5),horse),((2,4),tokin)]
  let low : Attackers := [((3,7),tokin),((3,6),dragon),((1,8),rook)]
  let side : Attackers := [((3,6),tokin),((3,7),tokin),((3,4),bishop),((3,8),bishop)]
  let lowerChoices := fun p => if p == (1,5) then limited.erase jumping else limited
  for z in ProfileAudit.squares do
    if nearby king z then continue
    let guard : Point × Piece := ((if z.1 ≤ 6 then (8,0) else (4,0)),⟨.sente,.king,false⟩)
    if ![(1,4),(3,6),(3,5),(3,4),(2,4)].contains z then
      let choices := fun p => if p == z && [(1,3),(3,3)].contains z then limited.erase jumping
        else limited
      unless geometry king (some z) (guard::high) (3,5) (2,5) choices do
        throw (IO.userError s!"Upper attack failed with extra at {z}")
    if [(1,4),(2,4)].contains z then
      unless geometry king (some z) (guard::low) (3,7) (2,7) lowerChoices do
        throw (IO.userError s!"Lower attack failed with extra at {z}")
    if z == (2,4) then
      unless geometry king (some z) (guard::side) (3,6) (2,6)
          (fun p => if p == (1,5) then [jumping] else limited) do
        throw (IO.userError s!"Side attack failed with extra at {z}")

end MatePatterns

end ProfileAudit

open ProfileAudit

def main : IO Unit := do
  ordinaryInterior
  sides
  tenth
  scarce
  far
  IO.println "Blocked layouts verified."
  MatePatterns.nine
  MatePatterns.ten
  IO.println "Interior mating patterns verified."
