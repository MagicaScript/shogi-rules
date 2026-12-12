import Shogi.Histories

/-!
Two 16-ply histories reach the same final position and have the same last
eight moves. Sente loses one on a Gote move. The other is neutral.
-/

namespace Shogi.Example

-- 7g7f 5a5b 8h3c+ 4c4d
def opening : List Move :=
  [.slide 56 47 false, .slide 4 13 false, .slide 64 24 true, .slide 23 32 false]

-- 3c4c 5b5a 4c3c 5a5b
def checks : List Move :=
  [.slide 24 23 false, .slide 13 4 false, .slide 23 24 false, .slide 4 13 false]

-- 5i4h 5b6b 4h5i 6b5b
def quiet : List Move :=
  [.slide 76 68 false, .slide 13 12 false, .slide 68 76 false, .slide 12 13 false]

def certify (rules : Rules) : Bool :=
  match follow rules start (opening ++ checks ++ checks ++ checks),
        follow rules start (opening ++ quiet ++ checks ++ checks) with
  | some a, some b =>
    a.now == b.now && a.now.turn == .sente && !givesCheck a.now &&
    (play? a.now (.slide 24 23 false)).isSome &&
    adjudicate rules a true == some (.win .gote) &&
    adjudicate rules b true == some .neutral
  | _, _ => false

end Shogi.Example
