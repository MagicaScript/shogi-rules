# Six turns to build a defense without captures

[MagicaScript](https://github.com/MagicaScript) · December 2026

If neither side may capture during setup, the shortest setup satisfying the [one-move defense requirements](OneMoveDefense.md#rules-and-quantifiers) takes **six of the defender's turns**, for either seat. Allowing captures reduces that minimum to four. The difference comes from the setup. In both questions the subsequent attack can use the full rules, including captures and drops.

The two players cooperate to build the position. Then keep the defender's board pieces fixed and let an adversary arrange the remaining material. The defender must be safe in every admissible completion and have a legal board reply after every legal enemy move. The rearranged positions need not be reachable.

## Six turns suffice

Both lines start from the ordinary array. They keep both hands empty after every ply.

| Defender | USI moves |
| --- | --- |
| Sente | `4i4h 1c1d 7i6h 2c2d 5i4i 3c3d 6i5h 4c4d 2h3h 5c5d 6h5i` |
| Gote | `9g9f 6a6b 8g8f 3a4b 7g7f 5a6a 6g6f 4a5b 5g5f 8b7b 4g4f 4b5a` |

Rotate Sente's formation by 180 degrees to obtain Gote's. In this orientation the king is on 6a. Only the friendly pieces are shown. Question marks indicate unrestricted squares.

```text
    987654321
a   LNSKS??NL
b   ??RGG??B?
c   PPPPPPPPP
```

All neighbors of 6a and both knight-check squares are occupied by friends. Any check must arrive by a capture on one of those seven squares. All seven captures, checking or otherwise, have an immediate answer.

| Enemy destination | Retake from | Pawn blocking the vacated ray |
| --- | --- | --- |
| 7a | Rook 7b | 8c |
| 5a, 6b | Gold 5b | 4c |
| 7b, 5b, 7c, 5c | Gold 6b | 6c |

Every other enemy move leaves at least eight of the nine pawns on rank c and the five neighbors of the king intact. If the defender had no board move, each remaining pawn would need a friendly blocker. The same reasoning applies one rank farther along unless the blocker lacks a straight forward move. Only an unpromoted bishop or knight can be such an exception. One bishop and two knights were behind the pawn line, so at most three exceptions can occur in front of it.

At least five files would therefore be full from c through i. These 35 pieces, the king and its five neighbors would require 41 pieces. This proves that a board move exists even after a quiet attack.

## Why five turns fail

### Necessary squares

The defender still has its original 20 pieces and the attacker has all 20 of its own available for rearrangement. Every adjacent square must be filled by a defender. Otherwise a promoted pawn or silver can already check. Every on-board source of a knight check must likewise be filled.

A safe attacking king can always accompany this test. Number ranks 0 through 8 from the defender's home rank. Consider the 18 squares on ranks 5 and 8. Unmoved defenders cannot control them by a step or jump. Each of at most five moved defenders excludes at most three candidates by its own occupation and short-range control. A step mover cannot reach both ranks, and a knight attacks only two squares. At least three candidates remain. Avoid the test square and surround the attacking king with promoted pawns wherever a neighboring square is empty. This blocks all distant sliders. The nine attacking pawns suffice even when one supplies the test check.

### Enumeration

[CaptureFreeSearch.lean](CaptureFreeSearch.lean) searches with the defender at the top. It erases all attacking pieces during setup. Since no captures are allowed, this only removes obstructions and king-safety restrictions. It never removes a friendly piece or supplies a drop. Every legal capture-free setup therefore appears among the layouts considered.

For each horizon, start with the original friendly array. For every piece, use its unobstructed destinations as candidates and check the path again on the current board. Disallow occupied destinations. Include both promotion choices wherever permitted and enforce mandatory promotion. Sort and merge equal layouts using the sequence of occupied squares with kind and promotion status. The defender owns every piece in this enumeration.

The search considers every possible final king square. For a candidate final square, count the missing friendly occupants among the king square itself, its neighbors and its enemy knight sources. A slide adds one vacancy if its source belongs to this set and removes one if its destination belongs to the set. Reject a branch only if **every** candidate either lies farther away than the remaining number of king steps or needs more new occupants than the remaining moves. One move fills at most one vacancy.

The [three-turn lower bound](OneMoveDefense.md#why-three-moves-cannot-suffice) already rules out shorter setups. The remaining counts are small enough to inspect by king location.

| Defender's turns | King 7a | King 5a | King 3a | Other locations | Total | Mating completions found |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 0 | 1 | 0 | 0 | 1 | 1 |
| 4 | 0 | 11 | 1 | 0 | 12 | 12 |
| 5 | 1 | 89 | 18 | 0 | 108 | 108 |

### Why each layout fails

The attacker places its king at 2i, puts two other pieces on the board and keeps the rest of its original stock in hand. For each candidate the program tries the following patterns.

- **King 5a.** A promoted pawn on 7a captures on 6a, supported by another on 7b. The reflected attack puts the pair on 3a and 3b and captures on 4a.
- **King 3a.** A knight from 3d or 1d captures on 2b and promotes. Its support comes from a knight on the other jump square or a promoted pawn on 1b.
- **King 7a.** A knight from 7d or 9d captures on 8b and promotes. A knight on the other jump square or a promoted pawn on 9b supplies the support.

A pattern counts only if the extra squares are distinct and available, both kings are initially safe, the attacking move is legal, the defender is checked and the defender has no legal continuation. The attack is an adjacent protected capture, with all other king escapes occupied by friends. The program uses the [board rules](Shogi/Board.lean) and the [legal continuation enumerator](Shogi/Enumeration.lean) to test the complete position. Every candidate fails in at least one admissible completion.

## Verification

The [Lean proof](Shogi/Formations/CaptureFree.lean) of `Shogi.Formations.CaptureFree.six_turns_suffice` verifies both setup histories, empty hands throughout, and the universal reply guarantee. It shares the [recapture](Shogi/Formations/Recaptures.lean), [forward movement](Shogi/Formations/ForwardMoves.lean) and [counting](Shogi/Formations/Counting.lean) lemmas with the four-turn result.

The lower bound combines the necessary-square argument, exhaustive computation and the explicit mating patterns above. The enumeration runs as a Lean program. Its completeness depends on the mathematical argument for the search and the implementation. The upper bound is a kernel-checked theorem.

With the [pinned toolchain](lean-toolchain), run from the repository root.

```sh
lake build Shogi.Formations.CaptureFree
lake env lean --run CaptureFreeSearch.lean
```

The program checks each row of the table and exits with an error if a layout lacks a mating completion. For the axiom audit and the rules used by both studies, see the [project verification instructions](README.md#reproduction). [Related work](OneMoveDefense.md#related-work-and-credits) compares the extremal question with existing one-ply mate and defense algorithms.
