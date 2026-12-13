import Std.Data.HashMap

/-!
Check the occupancy obstruction for the middle-rank formations.
A bit at position y denotes a friendly occupant on rank y.
Unknowns are relaxed. Every immobile legal deployment would have to
survive all the local tests and all three material bounds.
-/

namespace ColumnSearch

abbrev Mask := Nat

structure Case where
  fixed : Array Mask
  bishops : Nat
  lances : Nat
  pawn : Option (Nat × Nat) := none
  pinned : Option (Nat × Nat) := none

def full : Mask := 511

def popcounts : Array Nat := Id.run do
  let mut sizes := #[0]
  for i in [1:512] do
    sizes := sizes.push (sizes[i / 2]! + i % 2)
  return sizes

@[inline] def size (m : Mask) : Nat := popcounts[m]!

/-- An occupied-to-unoccupied transition must be an ordinary bishop. -/
@[inline] def gaps (m : Mask) := m &&& ((full ^^^ m) >>> 1)

def files (c : Case) (i : Nat) : Array Mask := Id.run do
  let mut choices := #[]
  let required := c.fixed[i]!
  for m in [:512] do
    if m &&& required == required && m &&& 384 != 0 && size (gaps m) ≤ c.bishops then
      choices := choices.push m
  return choices

/-- One file's contribution is settled as soon as we know both neighbors.
    A missing edge is treated as completely blocked. -/
def costs (left mid right exempt : Mask) (pawnFree : Bool) : Option (Nat × Nat) := Id.run do
  let absent := full ^^^ (left &&& right)
  let front := absent >>> 1
  let back := absent <<< 1
  let backward := (full ^^^ mid) <<< 1
  let limited := (mid &&& (full ^^^ exempt)) &&& (absent ||| front ||| backward ||| gaps mid)
  let vertical := limited &&& (front ||| back)
  let canPawn := mid &&& (mid >>> 1)
  if vertical &&& canPawn != vertical then return none
  let allowance := (pawnFree && limited &&& canPawn != 0).toNat
  return some (size vertical - allowance, size limited - allowance)

structure Prefix where
  left : Mask
  mid : Mask
  bishops : Nat
  lances : Nat
  limited : Nat
  deriving BEq, Hashable

abbrev Layer := Std.HashMap Prefix Nat

def advance (c : Case) (i : Nat) (states : Layer) : Layer := Id.run do
  let mut next : Layer := ∅
  let rightChoices := if i == 9 then #[full] else files c i
  let mut exempt := 0
  let mut pawnFree := true
  if let some (x,y) := c.pawn then
    if i == x+1 then
      exempt := 1 <<< y
      pawnFree := false
  if let some (x,y) := c.pinned then
    if i == x+1 then exempt := exempt ||| (1 <<< y)
  for (p,count) in states do
    for right in rightChoices do
      let bishops := p.bishops + size (gaps right)
      if bishops > c.bishops then continue
      let total := count + if i == 9 then 0 else size right
      if total + (8-i) > 39 then continue
      let some (lances,limited) :=
        (if i == 0 then some (0,0) else costs p.left p.mid right exempt pawnFree)
        | continue
      if p.lances + lances > c.lances || p.limited + limited > c.lances + 4 + c.bishops then
        continue
      let state : Prefix := ⟨p.mid,right,bishops,p.lances+lances,p.limited+limited⟩
      if total < next.getD state 100 then next := next.insert state total
  return next

def obstruction (c : Case) : Bool := Id.run do
  let mut states : Layer := (∅ : Layer).insert ⟨full,full,0,0,0⟩ c.pinned.isSome.toNat
  for i in [:10] do
    states := advance c i states
  return states.isEmpty

abbrev Point := Nat × Nat

inductive Design where
  | ring | lances | leftHorse | extraHorse | twoDragons | remotePair | edge
  deriving BEq

inductive Token where
  | king | dragon | horse | goldMover | pawn
  deriving BEq

abbrev Pattern := List (Point × Token)

def squares : List Point :=
  (List.range 9).flatMap fun x => (List.range 9).map fun y => (x,y)

def near (p q : Point) : Bool :=
  p != q && p.1 ≤ q.1+1 && q.1 ≤ p.1+1 && p.2 ≤ q.2+1 && q.2 ≤ p.2+1

def steps (p : Point) (role : Token) (q : Point) : Bool :=
  near p q && match role with
  | .goldMover => p.1 == q.1 || p.2 ≤ q.2
  | .pawn => p.1 == q.1 && q.2 == p.2+1
  | _ => true

def positions (king : Point) (version : Design) : Pattern :=
  let (x,y) := king
  let around := squares.filterMap fun q =>
    if !near king q then none else
    let (i,j) := q
    let token : Token :=
      if j+1 == y && (i == x+1 || (i+1 == x && version != .twoDragons)) then .dragon
      else if i+1 == x && j == y && version != .lances && version != .twoDragons then .horse
      else if i == x+1 && j == y && (version == .ring || version == .remotePair) then .horse
      else if i == x+1 && j == y+1 && version == .extraHorse then .pawn
      else .goldMover
    some (q,token)
  let extra : Pattern := match version with
  | .extraHorse => [((x+2,y-2),.horse)]
  | .twoDragons | .edge => [((x+2,y-2),.dragon)]
  | .remotePair => [((4,0),.goldMover),((5,0),.goldMover)]
  | _ => []
  (king,.king) :: (around ++ extra)

/-- Only an enemy bishop or lance could pin a defender. If the first
    square beyond a neighbor is a known defender, its ray is blocked. -/
def exposedRay (king source : Point) (fixed : Pattern) (bishops : Nat) : Option Point := do
  if !near king source then none else
  let diagonal := source.1 != king.1 && source.2 != king.2
  let below := source.1 == king.1 && source.2 == king.2+1
  if !(below || (diagonal && bishops > 0)) then none else
  let x := (2*source.1 : Int) - king.1
  let y := (2*source.2 : Int) - king.2
  if x < 0 || y < 0 || x ≥ 9 || y ≥ 9 then none else
  let farther := (x.toNat,y.toNat)
  if fixed.any (fun (p,_) => p == farther) then none else some farther

def masks (fixed : Pattern) (pinned : Option Point) : Array Mask := Id.run do
  let mut out := Array.replicate 9 0
  for q in squares do
    if fixed.any (fun (p,token) => p == q || (some p != pinned && steps p token q)) then
      out := out.set! q.1 (out[q.1]! ||| (1 <<< q.2))
  return out

def inspect (x y : Nat) (variant : Design) (name : String) : IO Unit := do
  let king := (x,y)
  let fixed := positions king variant
  let guards := fixed.countP fun (_,k) => k == .goldMover
  let horses := fixed.countP fun (_,k) => k == .horse
  let pawn := (fixed.find? (fun (_,k) => k == .pawn)).map Prod.fst
  let bishops := 2-horses
  -- Four of the gold movers are promoted knights. Any further gold
  -- movers in these constructions are promoted lances.
  unless 4 ≤ guards && guards ≤ 8 && horses ≤ 2 &&
      fixed.countP (fun (_,k) => k == .dragon) == 2 &&
      fixed.countP (fun (_,k) => k == .pawn) ≤ 1 &&
      decide (fixed.map Prod.fst).Nodup &&
      fixed.all (fun (q,_) => squares.contains q) do
    throw (IO.userError s!"Invalid inventory at {king}")
  let mut possiblePin : Option Point := none
  for (target,role) in fixed do
    if role == .king then continue
    -- A near recapture restores the target. The original departure
    -- square may only be left empty if it exposes no line.
    let defended := fixed.any fun (src,k) =>
      k != .king && steps src k target && (exposedRay king src fixed bishops).isNone
    unless defended do
      throw (IO.userError s!"Missing safe recapture at {target}, king {king}")
    if let some farther := exposedRay king target fixed bishops then
      if !steps target role farther then
        unless king == (2,6) && target == (1,5) && farther == (0,4) do
          throw (IO.userError s!"Unexpected potential pin at {target}, king {king}")
        possiblePin := some target
  let variations := if possiblePin.isSome then [none,possiblePin] else [none]
  for pin in variations do
    let c : Case := ⟨masks fixed pin,bishops-pin.isSome.toNat,8-guards,pawn,pin⟩
    unless obstruction c do throw (IO.userError s!"Unresolved layout for {king}, {name}")
    IO.println s!"King {king}   Pieces {fixed.length}   {name}{if pin.isSome then " with pin" else ""}"

end ColumnSearch

open ColumnSearch

def main : IO Unit := do
  for y in [1:7] do
    for x in [1:5] do
      match x,y with
      | 1,4 => inspect x y .lances "two promoted lances"
      | 3,5 => inspect x y .leftHorse "one promoted lance"
      | 1,5 | 2,5 | 3,6 | 4,6 => inspect x y .extraHorse "extra horse"
      | 2,6 => inspect x y .twoDragons "two dragons"
      | 1,6 => inspect x y .remotePair "remote pair"
      | _,_ => inspect x y .ring "ring"
  for y in [3,4] do inspect 0 y .edge "edge"
