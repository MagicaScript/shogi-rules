# How many pieces protect a shogi king against every deployment?

[MagicaScript](https://github.com/MagicaScript) · December 2026

**Four moves by the defender are necessary and sufficient**, from either side of the ordinary start. After a cooperative setup the defender can reveal only its own pieces, leaving every other square unspecified. Every admissible placement of the remaining material leaves the king safe, and every legal enemy move then permits an ordinary board reply.

Both shortest examples use a captured bishop. If neither player captures during setup, [six turns are necessary and sufficient](CaptureFreeDefense.md).

Without the opening constraint there is an exact answer for all 81 king squares if we ask for safety and a reply to every **check**. Let $d$ be the number of neighboring squares. Count the king itself. The minimum is

$$1+d+\mathbf{1}_{\{\text{edge square with an on-board enemy knight source}\}}.$$

In particular the home rank needs five pieces in a corner and seven elsewhere. On that rank the same minimum guarantees a reply even to a nonchecking move. The [classification for all enemy moves](ReplyMinimum.md) shows exactly where this stronger requirement costs extra pieces.

## Rules and quantifiers

Use the [Japan Shogi Association rules](https://www.shogi.or.jp/match/taikyoku_rules/) for movement, control, promotion, capture and drops. Fix a set of **friendly board pieces**, specifying their squares and promotion status, including the defending king. A completion puts the rest of the 40-piece stock anywhere on the board or in either hand. Both kings are on the board. Hands contain unpromoted pieces, no file has two unpromoted pawns of one color, and no unpromoted pawn, lance or knight occupies a dead rank. The attacking king must be safe. No square is required to be empty. A specification must admit a completion.

There are two requirements.

1. In **every** completion the defending king is safe. This is a conclusion, so an uncovered square that could already contain a checking enemy counts against the specification.
2. After every legal enemy checking move there is a legal reply moving a piece already on the board.

The stronger requirement extends item 2 to all enemy moves, including quiet moves and drops. A capture that removes the checker is a reply. An attack from a pinned piece still counts as control. The opening question asks when some legal game first reaches a friendly deployment satisfying these tests. Only the setup game must be reachable. The opponent can subsequently rearrange all the unspecified material, even into positions that no legal game could have produced. We may fix all friendly board pieces because revealing more of them only restricts the completions.

## Four moves from the start

Both lines use standard USI notation. The final drop returns the captured bishop to the board.

| Defender | Legal game from the ordinary start |
| --- | --- |
| Sente | `2h4h 3c3d 7i6h 2b7g 8h7g 1c1d B*5h` |
| Gote | `7g7f 8b6b 8h3c 2b3c 9g9f 3c4b 8g8f B*5b` |

The diagram shows only the defender's pieces in the three home ranks. Each question mark and all squares beyond the diagram are unrestricted. The letters are K for king, R for rook, B for bishop, G for gold, S for silver, N for knight, L for lance and P for pawn.

```text
     Sente                  Gote
    987654321             987654321
g   PPBPPPPPP         a   LNSGKGSNL
h   ???SBR???         b   ???RBB???
i   LN?GKGSNL         c   PPPPPP?PP
```

All neighbors of each king and both possible sources of a knight check contain friendly pieces. Consequently an enemy can give check only by **capturing on one of those squares**. A discovered attack from farther away cannot pass through a friendly neighbor. A drop cannot take an occupied square.

| Defender | Destination of enemy capture | Friendly recapture from | Shield after recapture |
| --- | --- | --- | --- |
| Sente | 4i, 6i, 4g, 6g | Bishop 5h | Pawn 5g |
| Sente | 4h, 5h | Gold 4i | Silver 3i |
| Sente | 6h | Bishop 7g | The recapture fills 6h |
| Gote | 4a, 6a, 4c, 6c | Bishop 5b | Pawn 5c |
| Gote | 6b, 5b | Gold 6a | Silver 7a |
| Gote | 4b | Gold 4a | Silver 3a |

Each recapture takes one step. The last column gives the piece that blocks a ray opened by the reply. Every other ray remains blocked. No enemy king can be the captured piece because each destination was controlled before the recapture. The table works even for an enemy capture there that gives no check.

Every other enemy move leaves the full ring around the king and at least seven of the eight pawns in the diagram. Suppose there were no board reply. Each surviving pawn needs a friendly blocker immediately ahead. Farther along those files, each friendly piece short of the last rank has a forward step, with at most two exceptions in all. The only types lacking this move are unpromoted bishops and knights. Both bishops and two knights are already fixed outside those eight files or behind the pawn line. If the enemy just took one, it is in the enemy hand. No piece advancing in those files opens a ray through the intact ring. Mandatory promotion, where relevant, still permits the move. An enemy king cannot occupy an attacked destination after a legal enemy move.

Thus at least five files must each contain a friendly pawn and six friendly pieces in front of it. Those 35 pieces plus the king and its five neighbors exceed the entire stock. This proves the stronger requirement.

### Why three moves cannot suffice

Rotate the board when necessary so the defender starts at the top and moves toward increasing rank numbers, with ranks $0,\ldots,8$. Every neighbor of the king and every on-board enemy knight source must be fixed. To see why, an unfilled neighbor could hold an enemy promoted pawn for an orthogonal check or a silver, horse or dragon for a diagonal check. A vacant knight source could hold a checking knight. In three turns the defender can add at most one captured piece to its original board inventory, since each addition needs a capture and a drop. The attacker therefore retains suitable material for each test, including a knight.

These tests also admit a safe attacking king. No defending unit can reach rank 6 or beyond on its first move. At most two can be that far forward by the third. Avoid their files and the immediately neighboring files when placing the attacking king on rank 8. At least three choices remain, safe from every step and jump. Surround the attacker's king with promoted pawns to block distant sliders. There are at least eight available pawns and at most five adjacent squares to fill, even allowing another pawn for the test. The checker itself is at rank 5 or closer to the defender, so these shields leave it undisturbed.

The king begins at file 5, rank 0. In at most three moves it can reach files 2 through 8 and ranks 0 through 3. On rank 1, at least two of the three required squares on that rank and both knight sources on rank 3 are initially empty. On rank 2, the three neighbors on rank 3 and both knight sources on rank 4 are empty. On rank 3 even the three squares on that rank and the three below them are empty. One move can fill at most one missing friendly square. Enemy moves cannot add friendly pieces.

On rank 0, a king one file from the center still needs three initially empty squares on rank 1. Farther away it needs at least two of them and at least two king moves. Neither is possible. The king therefore stays on 5a, since all three friendly moves must fill 4b, 5b and 6b in some order.

No enemy piece can reach any of these three squares by its second move. There is no first-move capture to supply an early drop. The opposing bishop and rook initially have their forward paths blocked by pawns. After one pawn-opening move their direct paths to rank 1 end on file 2. A rook shifted sideways on its first move still has a pawn in front of it. No short-range piece can reach that rank. Thus no earlier capture supplies a drop. The three required arrivals must be the rook from 8b to 5b and the silvers from 3a and 7a to 4b and 6b. Moving either gold would leave a required square vacant.

Complete this arrangement with enemy promoted pawns on 7a and 7b. The one on 7a takes 6a, checking from a square protected by the other. The silver on 6b cannot go straight backward, the rook on 5b cannot move diagonally, and the king has no other square. This is mate. Any incidental losses of friendly pieces during setup cannot improve this defense because a missing piece could be restored when completing the smaller specification.

## What Lean checks

[The main theorem](Shogi/Formations.lean) `Shogi.Formations.four_turns_suffice` proves the two cooperative setups and the stronger reply guarantee. It uses the board rules of this repository and checks the histories in both the WCSC36 and JSA profiles. The proof has three parts.

1. [Recaptures](Shogi/Formations/Recaptures.lean) bounds enemy control by allowing any step, the appropriate knight jumps and unblocked slider rays through every unspecified square. It validates the seven responses for each side and proves an enemy king cannot move onto a protected target.
2. [Forward moves](Shogi/Formations/ForwardMoves.lean) proves that an unblocked step gives a legal board move in the selected files, including a capture or mandatory promotion. A vacated knight source is known empty, so it cannot introduce a new knight check.
3. [Counting](Shogi/Formations/Counting.lean) charges at most one of eight files to the enemy destination and at most two to exceptional pieces. Without a legal move the remaining files and six home pieces would force at least 41 pieces on the board.

The theorem allows a larger class of completions than the physical ones. Besides the fixed friendly pieces and ordinary king status, it needs only the upper bounds of 40 pieces on the board and six bishops or knights combined. It places no restrictions on the enemy hand. The lower bound and the following all-square classification are mathematical proofs in this article.

With the [pinned Lean toolchain](lean-toolchain), run the scoped build from the repository root.

```sh
lake build Shogi.Formations
```

The [project verification instructions](README.md#reproduction) include the axiom audit.

## The minimum at every king square

In the following arguments the defender moves down and the attacker moves up. Write $(x,y)$ for an offset from the king, with positive $y$ downward. A promoted knight moves as a gold. A dragon is a promoted rook and a horse is a promoted bishop. Each construction admits a completion by placing the attacking king far away, shielding it with promoted pawns and putting unused material in hand.

| Location of defending king | Minimum, including king |
| --- | ---: |
| Interior | 9 |
| Noncorner edge, ranks 0–6 | 7 |
| Noncorner edge, ranks 7–8 | 6 |
| Home corner, rank 0 | 5 |
| Far corner, rank 8 | 4 |

### Vacancies

For the lower bounds it suffices to consider specifications of at most eight pieces. Any missing neighbor can contain an enemy piece giving check. A promoted pawn covers orthogonal directions. For a diagonal, use a silver, dragon or horse. At most seven specified non-kings cannot exhaust the four silvers and four major pieces. Similarly, every available knight-check square must be filled unless all four knights are fixed.

These completions can always accommodate a safe attacking king. Exclude each specified unit's square and its one-step or knight-jump coverage, at most nine squares per unit including its own. At least nine squares remain. Choose one other than the new checker. Fill empty neighboring squares around the attacking king with the attacker's promoted pawns to cut off all long rays. There are enough pawns even if seven were specified and one supplied the original check. The rest can go in hand.

### Interior and far edges

For an interior king fill the eight neighbors with four promoted knights, two dragons and two horses, in any order. There is no opposing knight, rook or bishop. The only possible long pin comes from a lance below the king. Every neighbor has two other neighbors of the king adjacent to it orthogonally. At most one of the two is pinned. The other can recapture.

For a noncorner edge king on rank 7 or 8, fill the five neighbors with two dragons, two horses and a gold. No on-board knight source exists. There is no room for a lance beyond the forward neighbor. Every neighbor has another neighbor of the king one orthogonal step away, free to recapture.

For a far corner, put a dragon on each orthogonal neighbor and a horse on the diagonal. No rook remains, and a lance cannot check from beyond this rank. Either dragon is free to recapture an attack on the other or on the horse.

### Noncorner edges on ranks 0 through 6

Put four promoted knights on the two neighbors along the edge and the two diagonal neighbors. Put a bishop one step straight inward from the edge and a horse one further step inward. Both bishops and all knights are used. The two diagonal guards cannot be pinned. Between them they can retake all three orthogonal neighbors by orthogonal steps. Either diagonal guard can itself be retaken from the horse's square. The intervening bishop prevents a pin of the horse.

To rule out six pieces, all five neighbors would have to be occupied and all four knights used, since no square beyond the immediate ring is fixed. Four of the neighbors are therefore knights in some promotion state. At most one other unit is committed, leaving at least one rook, one bishop and three lances available to the attacker. The following mates work for every choice of this fifth unit. Take the attacking king far away, with any needed promoted-pawn shields. All unmentioned material can go in hand.

**Home rank.** Choose the positive horizontal direction along the edge to allow two more files. A promoted pawn goes from $(2,0)$ to $(1,0)$, supported by another on $(2,1)$. A lance on $(0,2)$ pins the occupant of $(0,1)$ and a bishop on $(2,2)$ pins that of $(1,1)$. Neither other neighbor can retake.

**Side edge, ranks 2–6.** Choose positive $x$ inward. A promoted pawn moves from $(0,-2)$ to $(0,-1)$, supported by a silver on $(1,-2)$. A bishop on $(2,-2)$ and a rook on $(2,0)$ pin $(1,-1)$ and $(1,0)$. No knight jumps backward.

**Side edge, rank 1.** Again choose positive $x$ inward. There are three cases because a defending knight can jump toward the lower target from the home rank.

- If $(1,-1)$ is not an unpromoted knight, a promoted pawn takes $(0,1)$ from $(0,2)$, supported by another on $(1,2)$. A rook on $(2,0)$ and bishop on $(2,2)$ pin $(1,0)$ and $(1,1)$.
- If $(1,-1)$ is an unpromoted knight but $(0,-1)$ is not, a promoted pawn takes $(1,1)$ from $(2,1)$, supported by another on $(2,2)$. A lance on $(0,2)$ and rook on $(2,0)$ pin $(0,1)$ and $(1,0)$.
- If both are unpromoted knights, a horse takes $(1,-1)$ from $(2,-1)$. A dragon on $(2,0)$ guards the horse and pins $(1,0)$.

Each check comes from an adjacent protected square. Every other escape square contains a friendly piece. There is no interposition and the listed pins or movement restrictions prevent all recaptures.

### Home corner

Take the king at $(0,0)$, with the board extending to the right and down. The three neighbors are necessary. Four pieces altogether would still leave an enemy knight available to attack from $(1,2)$.

Five suffice. Place promoted knights on all three neighbors and on $(2,0)$. There are no enemy knights. The promoted knight on $(2,0)$ retakes on either $(1,0)$ or $(1,1)$. The promoted knight on $(1,0)$ retakes on $(0,1)$, with $(2,0)$ still shielding the back rank. This completes the classification for checking moves.

## Quiet moves on the home rank

### Noncorner

In the seven-piece construction the additional horse can itself be retaken by a diagonal guard. If all seven remain, assume for contradiction that no friendly board move exists. No enemy bishop or knight exists. At least one diagonal guard has an outward horizontal step on the board. This step opens no line to the king. Hence at least one additional file must have a friendly piece at rank 1.

From rank 1 onward every one of these four files must remain full to rank 8. Every friendly unit short of the last rank can step forward except the fixed unpromoted bishop in the center, already backed by the horse on rank 2. The king remains shielded. The four files and the three back-rank units already require 35 pieces.

On rank 8 a friendly piece must be able to move sideways or diagonally back toward the next file, since unpromoted pawns, lances and knights cannot occupy that rank. In the latter case a friendly blocker on rank 7 in that next file also forces a friendly piece on rank 8 by its forward move. Thus all nine bottom squares must be friendly. This raises the count to 40 and leaves no room for the opposing king.

### Corner

In the five-piece construction a capture on $(2,0)$ is answered from $(1,0)$. Assume that all five pieces remain and no board reply exists. Use file numbers $0,\ldots,8$ starting at the king's edge. Call a square **filled** when it contains a defender.

The promoted knight at $(2,0)$ can step outward and forward while $(1,0)$ shields the king. Hence files 0 through 3 all have ranks 0 and 1 filled. The promoted knight at $(0,1)$ can move forward along its own ray, so $(0,2)$ is filled. This in turn frees the same piece to move diagonally, forcing $(1,2)$ filled too.

Only the promoted knight at $(1,1)$ could still be pinned. Its forward square is filled. Every other non-king unit outside the three neighbors can move without exposing the king. Two elementary consequences suffice.

1. Each transition down a file from a filled square to an unfilled one requires an unpromoted bishop at the upper square. All knights are already promoted. There are at most **two transitions** on the board. Where a gap begins at rank $q$ after a filled square, the bishop at $q-1$ forces rank $q$ filled in both neighboring files that exist.
2. A run of $m\ge2$ consecutive unfilled squares forces every filled square beside that run in a neighboring file to be an unpromoted pawn or lance. A horizontal step and at least one diagonal step would enter unfilled squares. Every other available type has either the horizontal step or both diagonals toward that file. At most one unpromoted pawn fits in a file. If all $m$ adjacent squares are filled, that file therefore uses at least $m-1$ lances. The inequality $m\le1+\ell$ also holds for a singleton or empty run, where $\ell$ counts lances in the adjacent file.

At least two of the first four files are full, because each starts filled and there are at most two transitions. A filled bottom square forces the next file to contain a friendly piece on rank 8 or rank 7, by horizontal or backward diagonal mobility. In the second case, if rank 8 is unfilled, the unit on rank 7 is a bishop and forces rank 8 in the following file. Thus each of the last four files has at least one filled square.

It remains to show that the first **five** files have at most nine unfilled squares among their 45. Write $m_i$ for the number unfilled and $\ell_i$ for the number of unpromoted lances on file $i$. Call one of files 0 through 3 incomplete if $m_i>0$.

- **None incomplete.** Only file 4 can contribute.
- **Only file 3 incomplete.** The gaps in files 3 and 4 are disjoint. A leading empty run on file 4 must end before the first gap on file 3. Two runs starting after filled squares in adjacent files cannot overlap because the later start must be filled in the other file by the bishop rule. The total is at most nine.
- **Only file $i<3$ incomplete.** Choose an adjacent full file other than 3. File 3 is full beside file 4. The runs on $i$ and 4 number at most three altogether, allowing one leading run on 4 and two transitions. At most three cells belong to singleton runs. The longer runs need pawns or lances on the two distinct full files beside them, at most two pawns and four lances. Thus $m_i+m_4\le9$.
- **Two incomplete.** Both transitions are now used, so each incomplete file has one run and file 4 can have only a leading run. Adjacent runs are disjoint by the bishop rule. Each run has all its adjacent squares filled in either neighboring file. For the following five pairs choose the three distinct files shown beside them, one for each run in the order listed.

| Incomplete pair and file 4 | Adjacent files used |
| --- | --- |
| 0, 1, 4 | 1, 2, 3 |
| 0, 3, 4 | 1, 2, 3 |
| 1, 2, 4 | 0, 1, 3 |
| 1, 3, 4 | 0, 2, 3 |
| 2, 3, 4 | 1, 2, 3 |

In these five cases the sum is at most three plus four lances. For the remaining pair 0 and 2, full file 1 lies beside both missing runs, and full file 3 lies beside those on 2 and 4. Consequently

$$m_0+m_2+m_4\le3+\ell_1+\ell_3+\min(\ell_1,\ell_3)\le9.$$

There must be at least $45-9+4=40$ defending pieces. This contradiction proves the corner result, including nonchecking moves.

## Related work and credits

Akihiko Sano, Tsuyoshi Hashimoto, Jun Nagashima and Hiroyuki Iida describe [one-ply mate detection for endgame search](https://ipsj.ixsq.nii.ac.jp/record/97562/files/IPSJ-GPWS2004002.pdf) at the 2004 Game Programming Workshop. Their method uses the king's neighborhood in a specified position. Sano, Hashimoto and Iida study [defensive moves against a one-ply mating threat](https://ipsj.ixsq.nii.ac.jp/records/97593) at the 2005 workshop. That question starts with a particular threat and generates replies.

The extremal question here fixes one side's board pieces alone. The rest of the material can be rearranged before the attack. The quantities minimized are the setup length from the ordinary array and the number of friendly pieces needed at each king square. The reply guarantee also tests nonchecking moves in the opening and home-rank results. The constructions, bounds and formal proofs are project research.

## Scope

These are static guarantees about one board move. The completions need not be reachable. Only the setup games are constrained to start from the ordinary array. They demonstrate cooperative reachability. Whether the defender can force a given deployment against resistance is a separate question. Clocks, repetition, declarations and tournament adjudication are outside the local move test. The comparison with related work makes no claim of historical priority.
