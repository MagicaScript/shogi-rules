# Two replies from a shogi corner

[MagicaScript](https://github.com/MagicaScript) · December 2026

**Six friendly pieces, counting the king, are necessary and sufficient to guarantee two board replies from a home corner.** The same minimum holds if the opponent must give check on both turns and the defender may also drop pieces.

A [single reply](OneMoveDefense.md#home-corner) needs five. A sixth defender gives the first reply a second purpose. It opens a square where another guard can move if the next attack is quiet. A particular assignment of the six defenders gives [a third reply after two checks](ThreeChecks.md) and, with an extended strategy, [three replies against unrestricted attacks](ThreeReplies.md).

## The question

Use the [standard stock and completion conditions](OneMoveDefense.md#rules-and-quantifiers) and [Japan Shogi Association movement rules](https://www.shogi.or.jp/match/taikyoku_rules/). Fix the locations, kinds and promotion states of some friendly pieces, including a king in its home corner. No empty square is specified. Distribute all remaining material on either side of the board or in either hand, subject to the usual placement restrictions, both kings being on the board and the attacking king being safe. A specification must admit a completion.

The defending king must be safe in **every** completion. From each one, the attacker moves first. After every legal attack there must be a legal reply by a defending piece already on the board. Choose that reply so that every legal second attack again admits a board reply. Attacks may be moves or drops, with or without check. The four plies follow the ordinary rules on the same board. The adversary arranges the material only once.

All coordinates run from 0 through 8. Put the defending king at $(0,0)$, advancing toward increasing rank numbers. Rotation with color exchange and horizontal reflection cover either home corner for either side.

## Six suffice

| Rank | File 0 | File 1 | File 2 |
| --- | --- | --- | --- |
| 0 | King | $a$ dragon | Unspecified |
| 1 | $b$ promoted knight | $c$ horse | $e$ dragon |
| 2 | Unspecified | $d$ horse | Unspecified |

A dragon is a promoted rook and a horse is a promoted bishop. Each can take any adjacent step. **Any permutation** of the two dragons and two horses on $a,c,d,e$ works. The five letters denote squares throughout the proof. A distant opposing king with all unused pieces in hand gives one completion.

The three neighbors of the king and the only enemy knight source $d$ are friendly. The king is safe. All four major pieces belong to the defender. Even after an enemy capture, a captured major piece must spend the defender's next turn in the enemy hand.

### The guards

Each letter has at least two adjacent guards among the four major pieces.

| Target | Guards |
| --- | --- |
| $a$ | $c,e$ |
| $b$ | $a,c$ |
| $c$ | $a,d,e$ |
| $d$ | $c,e$ |
| $e$ | $a,c,d$ |

Suppose an enemy move takes a man on a lettered square. Recapture with one of the listed guards. The table still supplies a guard if one of $a,c,d,e$ is already empty. An enemy king cannot have made this capture, since a remaining guard controls the destination.

For the first capture no enemy major piece is on the board. The same holds for a second capture, since the second move could not both drop a captured major and take another defender. After the recapture, $b$ remains friendly and all the other letters are friendly or empty. A lance cannot get through $b$. No adjacent enemy or checking knight is present. The king is safe even if two letters now stand empty.

### Choosing the first reply

If the enemy captures on a letter, recapture as above. The guard's departure leaves exactly one letter empty, among $a,c,d,e$. Every other letter except $b$ still carries a promoted major piece.

Otherwise all six men survive. The counting argument below guarantees a board move. Choose one that leaves $b$ occupied. The king is blocked. If the promoted knight on $b$ could move, its only free destination would be $(0,2)$. The promoted major on $c$ can make that move too. Its departure exposes no bishop line. Thus a move preserving $b$ always exists.

This reply either leaves the original formation intact or creates exactly one empty letter among $a,c,d,e$. In the latter case there are still three promoted major pieces on the other three of those squares.

### Answering the second attack

A capture on a surviving letter has already been handled by the guard table. Suppose now that all surviving letters remain friendly.

- If the first reply vacated $a,c$ or $d$, move the major piece on $e$ into that square.
- If it vacated $e$, move the major piece on $d$ into $e$.

The old vacancy is still empty or contains an enemy. The moving guard controls it, so it cannot contain the enemy king. The new vacancy is $d$ or $e$. This leaves a friendly ring and no checking knight on $d$. It works even if the attacker has just dropped a rook or bishop. In particular, filling $a$ can interpose against a rook dropped farther along rank 0.

If the original formation survived both attacks and the first reply, apply the counting argument once more. This proves the upper bound.

## Why the intact formation always has a move

Assume the attacker is safe and no friendly board move is possible. A square is **filled** if it holds a defender. All four major pieces are fixed. Only a hostile lance could pin a defender, and only $b$ could be pinned. The four major pieces can therefore take any adjacent step to a square that is not filled. A legal attacking king cannot occupy such a controlled square.

Their steps force the first four files filled on ranks 0 through 2, and the first three files filled on rank 3. In particular $(0,2)$ is filled, removing the possible lance pin. Every on-board step or jump of every defender now needs a friendly blocker. A mandatory promotion still allows the move.

A filled square above an unfilled one requires an unpromoted knight. Every other available man short of the bottom has a forward step, and the king's forward square is filled. The promoted knight on $b$ leaves at most three ordinary knights, so one of the first four files is full.

The whole bottom rank is therefore filled. At the bottom, a piece able to move horizontally requires the adjacent bottom square filled. The other possibility is a silver. Its backward diagonal requires a blocker on rank 7 in the adjacent file. That blocker forces the square below it filled because an unpromoted knight cannot stand on rank 7.

Two consecutive files cannot both lack a defender on rank 7. Otherwise the first of their bottom men could move straight back if it moves as a gold, or diagonally back if it is a silver. Consequently **the last four files need at least six defenders**.

### The first five files need at least 34

For each of the first five files record a nine-bit mask of its filled ranks. Bit zero represents rank 0. Give file 0 a completely filled neighbor to the left and file 4 a completely filled neighbor to the right. The latter relaxation can only give defenders more blockers.

Apply two charges to each file.

1. Each filled square with a gap immediately ahead requires a knight. Both of its on-board forward jumps must be blocked. Count the forced knights as $j$.
2. Among the remaining filled squares, count as $v$ those having both a free gold move and a free diagonal step. Neither a gold mover nor a silver fits. The occupant must be an ordinary pawn, lance or knight, so such a square on rank 8 is impossible. At most one of the $v$ men can be a pawn. The file therefore uses at least $j+\max(0,v-1)$ knights and lances combined.

The king and the four promoted majors have all their adjacent moves blocked. They never receive a charge. The five files together have budget three for the first charge and seven for the second.

[Files.lean](Shogi/Formations/Corner/Files.lean) proves the resulting finite inequality. Its theorem `Shogi.Corner.five_files` takes five masks with the required filled cells and the two charge bounds, and concludes that their total population is at least 34. An impossible jump or bottom piece incurs a charge of eight. The proof checks the coverage of the candidate lists, then eliminates every total at most 33 in the Lean kernel.

We would need at least $34+6=40$ defenders. The opposing king needs one of the 40 pieces. This contradiction proves the required mobility.

## Five fail even against checks

The [vacancy argument](OneMoveDefense.md#vacancies) forces friendly occupants on $a,b,c$. Fewer than five pieces also fail the first knight test. With exactly five pieces write $z$ for the extra man. Either $z$ is on $d$, or all four non-kings must be knights in some promotion state.

We exhibit an admissible completion and mate in one or three plies in each case. Every check is adjacent or by a knight, so a defending drop cannot help. Use a promoted pawn for every attacking gold mover. The attacker's king can be placed at $(8,5)$, switching to $(8,0)$ if a distant extra knight lies within two ranks and two files of that square. All unused material goes in the attacker's hand.

### The knight source is occupied

**An enemy bishop is available.** Put a bishop on $(2,2)$ to pin $c$ and a lance on $(0,2)$ to pin $b$. A promoted pawn from $(2,0)$ takes $a$, protected by another on $e$. The man on $d$ cannot retake through $c$. If no lance is available, all four defenders are lances in some promotion state. The man on $b$ then lacks the backward diagonal to $a$ and needs no pin.

**Both bishops are committed.** Put a lance on $(0,2)$ to pin $b$. At least two lances and two knights are available to the attacker. In the cases below use “rook” for either promotion state of a defending rook.

- If $d$ holds no rook, attack $a$ twice. Promoted pawns come first from $(2,0)$ and then from $e$, both protected on $a$ by a knight on $(2,2)$. Only $c$ can recapture the first time. After that the second checker controls the vacated $c$ by its straight backward step. The defender on $d$ cannot move two ranks backward to $a$.
- If $d$ holds a rook, start with a knight from $(2,4)$ taking $d$ without promotion. Only $c$ can retake. If that man was not a rook, a promoted pawn from $(2,0)$ now takes $a$, protected by another on $e$. Again the checker covers the empty $c$.
- If $c$ and $d$ both held rooks, use the same knight capture. After the recapture a second knight from $(0,4)$ takes $d$ without promotion. Put a promoted pawn on $e$ to cover the vacated $c$. The bishop or horse on $a$ cannot retake on $d$.

In each line where the first recapture is impossible, the first attack already mates.

### The knight source is unspecified

All four non-kings are knights or promoted knights. Usually a promoted pawn from $(2,0)$ takes $a$, supported by another on $e$, with a bishop on $(2,2)$ pinning $c$. The man on $b$ cannot move diagonally backward. If $z$ occupies $e$, replace the supporting pawn by a rook on $(3,0)$, which protects along the line opened by the capture. Only two further cases remain.

- If $z=(2,2)$, a promoted pawn from $e$ takes $c$, protected by another on $d$. A rook on $(2,0)$ pins $a$ and a lance on $(0,2)$ pins $b$. The extra knight cannot take diagonally backward.
- If $z=(2,0)$, a promoted pawn from $d$ takes $b$, supported by another on $(0,2)$. A bishop on $(2,2)$ pins $c$. Only $a$ can recapture. The pawn on $(0,2)$ now takes $b$, protected by a lance on $(0,3)$. A further promoted pawn on $e$ controls the vacated $a$.

## Verification and scope

[CornerMates.lean](CornerMates.lean) tests these attacks against every assignment that passes the two vacancy tests. It checks the stock, both kings, the attacking moves and possible evasions with the [board model](Shogi/Board.lean). For an adjacent or knight check it suffices to test king moves and all captures of the checker.

| Fifth defender | Mate on the first attack | Mate on the second attack | Total |
| --- | ---: | ---: | ---: |
| On $d$ | 25,672 | 1,672 | 27,344 |
| Elsewhere | 1,064 | 8 | 1,072 |
| Total | 26,736 | 1,680 | 28,416 |

The counts describe the given attacking patterns. A different completion might mate sooner.

From the repository root, use the [pinned Lean toolchain](lean-toolchain).

```sh
lake build Shogi.Formations.Corner
lake env lean --run CornerMates.lean
```

[The upper theorem](Shogi/Formations/Corner.lean) `Shogi.Corner.two_board_replies` is checked in the Lean kernel. It uses `play?` for both attacks and both replies. In this orientation the defender is Gote at square 0. The hypotheses impose the six-piece formation and elementary placement restrictions at the start and after each attack. These include the 39-defender bound, the four major pieces, the knight and lance stocks, live ranks, ordinary kings and one unpromoted pawn per file. No mobility or response is assumed.

The attack sweep in the lower bound is an executable check of the written proof. The completions can be unreachable. The result concerns two local replies and gives no setup bound from the initial array.

## Related work

[Akihiro Kishimoto's 2011 survey](https://www.jstage.jst.go.jp/article/jjsai/26/4/26_392/_article/-char/en) describes fixed-depth tests for one- and three-ply mates within a search of a given position. [The earlier defense study](OneMoveDefense.md#related-work-and-credits) compares one-ply detection and defensive move generation. [The comparison with Z positions](ReplyMinimum.md#comparison-with-z-positions) illustrates why arbitrary opposing hands and arbitrary board completions yield different problems.

The extremal question here fixes only friendly men, minimizes their number over all specifications, and requires success against every completion. The second turn uses the vacancy and hand changes created by actual play. No historical priority is claimed.
