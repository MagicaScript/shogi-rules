# Minimum one-move defenses in standard shogi

[MagicaScript](https://github.com/MagicaScript) · December 2026

The defending king at $(1,6)$ needs **eleven friendly pieces**, counting itself. Every other king square, except its mirror image, needs at most ten. The table gives the exact minimum for a safe king and a board reply to **every** legal enemy move, including quiet moves and drops.

The [earlier calculation](OneMoveDefense.md#the-minimum-at-every-king-square) guarantees a reply to every check. Here a position with a safe king and no board move can refute the stronger requirement. A friendly drop does not count as a board reply.

Fix only the friendly pieces in the proposed defense. Every other square is unspecified. Arrange the rest of the 40-piece stock adversarially, subject to [standard placement conditions and a safe attacking king](OneMoveDefense.md#rules-and-quantifiers). The defense must admit at least one such completion and keep its own king safe in all of them.

**Row 0 is the defender's home rank. Row 8 is the attacker's home rank.** The defender advances toward higher ranks. The attacker advances toward lower ranks. Reflect horizontally so the defending king is at $(x,y)$ with $0\le x\le4$. Thus $x$ is the distance in files from the nearer edge.

| Rank $y$ | $x=0$ | $x=1$ | $x=2$ | $x=3$ | $x=4$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 5 | 7 | 7 | 7 | 7 |
| 1 | 7 | 9 | 9 | 9 | 9 |
| 2 | 7 | 9 | 9 | 9 | 9 |
| 3 | 7 | 9 | 9 | 9 | 9 |
| 4 | 7 | 9 | 9 | 9 | 9 |
| 5 | 8 | 10 | 10 | 9 | 9 |
| 6 | 8 | 11 | 10 | 10 | 10 |
| 7 | 8 | 9 | 9 | 9 | 9 |
| 8 | 6 | 8 | 8 | 8 | 8 |

The [home-rank argument](OneMoveDefense.md#quiet-moves-on-the-home-rank) gives row 0. The [far-rank argument](EndRanks.md) gives rows 7 and 8. This article proves rows 1 through 6. The [Lean program](ColumnSearch.lean) checks the middle-rank counts used in the constructions.

Keeping the same completion for a second attack yields a different question. At a home corner the minimum [rises from five to six](TwoReplies.md).

## Constructions

Call the four diagonal neighbors corners of the ring around the king. Descriptions such as upper and lower use the board diagram, with smaller ranks above. Under the [Japan Shogi Association rules](https://www.shogi.or.jp/match/taikyoku_rules/), a promoted knight or lance moves as a gold. A horse is a promoted bishop and a dragon a promoted rook.

### Side edges

For $y=1,2$ use the [seven-piece construction](OneMoveDefense.md#noncorner-edges-on-ranks-0-through-6) with the bishop one square inward and horse two squares inward. It already answers every check or capture on the ring. If the horse is captured, the upper diagonal guard retakes it by a forward diagonal step.

For $y=3,4$ use two dragons, at $(1,y-1)$ and $(2,y-2)$, and promoted knights on the four remaining neighbors. The near dragon retakes a capture of its distant partner along their common diagonal. The distant dragon shields that diagonal whenever the near dragon retakes on the upper neighbor. A promoted knight on the inward neighbor retakes either diagonal or the lower neighbor. The upper neighbor can take on the inward neighbor. These moves expose no rook line because both rooks are committed.

For $y=5,6$ put a dragon one square inward and promoted knights on the four other neighbors. Put a second dragon and a horse beside one another at $(4,0)$ and $(5,0)$. The distant pair can retake for one another. The central dragon covers each other neighbor, and the upper neighbor covers the dragon.

All side constructions use all four knights. The entire ring is filled by friends. No hostile move can check from outside it. This leaves only quiet moves that preserve all specified pieces.

For $y=1,2$, the vertical neighbors can step away along their own line without exposing the king. The diagonal guards cannot be pinned. The horse controls the next file inward. If no move exists, the first four files are full from rank $y-1$ onward. The first two files also contain rank $y-2$ when that rank exists. All knights and both bishops are fixed, and the sole unpromoted bishop already has a blocker in front. Every other unit short of the bottom can advance. A bottom unit needs a horizontal or backward diagonal blocker in the next file. A blocker on rank 7 in turn forces the bottom filled. Thus the whole bottom is filled. For $y=1$ this already needs 41 pieces. For $y=2$ it needs 39. But file 3 has height at least eight. File 4 must have height at least three, since otherwise six consecutive units on file 3 would lack both a horizontal and a diagonal blocker and would need to be unpromoted pawns or lances. Only one pawn and four lances are available there.

For $y=5,6$, the king, its neighbors and the inward dragon's controls require three filled ranks on files 0 through 2, nine units. The remote pair forces ranks 0 and 1 filled on files 3 through 6. At most one remaining ordinary bishop can interrupt forward movement in these four files. A potentially pinned upper diagonal guard has a friendly piece directly ahead. Every other relevant forward step is available geometrically, including a step along a vertical pin. At least three of the four files are therefore full and the fourth has at least two units, giving another 29. From any full file, bottom mobility forces a unit on rank 8 or 7 in each subsequent file. If rank 8 is missing, a blocker on rank 7 must be a bishop and forces rank 8 on the next file. Files 7 and 8 add at least two. Forty defenders would leave no room for an attacking king.

The remaining side cases $y=3,4$ are included in the finite count below.

### Interior

Start with dragons on both upper diagonal neighbors, horses at the left and right, and promoted knights on the remaining four neighbors. Use this nine-piece ring except in the cases listed below.

| $(x,y)$ | Changes |
| --- | --- |
| $(1,4)$ | Replace both horses by promoted lances. |
| $(3,5)$ | Replace the right horse by a promoted lance. |
| $(1,5),(2,5),(3,6),(4,6)$ | Move the right horse to $(x+2,y-2)$. Put the lower right promoted knight on the vacated side and an unpromoted pawn on the lower right. |
| $(2,6)$ | Use dragons on the upper right and at $(x+2,y-2)$. Use four promoted knights and three promoted lances on the other seven neighbors, in any order. |
| $(1,6)$ | Add two promoted lances on $(4,0)$ and $(5,0)$. |

In every row all knights and rooks are fixed. A check therefore requires a capture on a neighbor. A diagonal target has a side guard that can move vertically. The upper neighbor covers either side by a forward diagonal step. Either side covers the lower neighbor. For a capture on the upper neighbor, use an upper diagonal dragon. If just one bishop remains, at most one of the two dragons can be pinned. For $(1,4)$ the dragon on file 0 cannot be pinned diagonally. For $(2,6)$ the only adjacent dragon has another dragon behind it. All other cases leave the attacker no bishop. The lower right pawn in the ten-piece construction is never needed as a recapturing man.

The extra horse or dragon at $(x+2,y-2)$ is defended by the upper right dragon. Recapturing along their diagonal preserves the barrier. The remote pair at $(1,6)$ recaptures for one another.

## Excluding immobility by counting files

Apply the following count to every interior construction and to the side dragons at ranks 3 and 4. Suppose all specified pieces remain but no board move exists. A square is **filled** if it holds a defender.

No enemy rook remains. A possible vertical lance pin below the king does not prevent a step forward on the same ray. The same is true of a diagonal pin on a lower corner and a diagonal step outward. If the destination is on the board, no move means it too is filled. This removes the pin. An upper diagonal dragon can likewise advance along its potential pin line by its backward diagonal step. The same argument covers captures of enemy blockers. A legal enemy king cannot occupy a geometrically controlled destination.

There is only one exception. At $(2,6)$, the upper left gold mover on $(1,5)$ may be pinned by a bishop or horse on $(0,4)$. Count this case twice. With no pin, require all the guard's controls to be filled. With a pin, leave its other controls unrestricted, reserve a bishop for the attacker and reduce the defender's board budget to 38. Its forward square is filled in either case.

The constructive implications can now be checked by a short finite computation. [ColumnSearch.lean](ColumnSearch.lean) enumerates nine-bit file masks. The following explains why rejecting every candidate proves the desired result.

1. Mark each specified defender's square and all its adjacent step destinations, subject to the pin exception. Include all the king's neighbors because the ring is filled by construction. For dragons and horses the adjacent steps in all directions suffice. Long moves need no separate conditions. At the known unpromoted pawn only its forward step is marked.
2. A transition from filled to unfilled going down a file requires an unpromoted bishop on the upper square. All knights and rooks are fixed in promoted form. Reject if transitions exceed the number of uncommitted bishops. At least one marked file must reach the bottom because the marked files outnumber all possible transitions. Bottom mobility then gives at least one occupied square on rank 7 or 8 in every file, by the argument above.
3. Examine three neighboring file masks at a time. Treat a missing edge file as filled. For every filled square in the middle file, test whether all on-board gold moves are blocked. If any is free, the occupant must be an unpromoted pawn, lance, silver or bishop. Let $a$ be the number of these squares, excluding the fixed pawn and pinned guard if present. If a diagonal is also free, neither silver nor bishop fits. Let $v$ count these latter squares. Each of them must allow a pawn or lance, so it must have a filled square immediately ahead.
4. Allow one pawn in the file if a square counted by $a$ has a filled square ahead and the file has no already fixed unpromoted pawn. Let this allowance be $u$, either zero or one. The file uses at least $\max(0,v-u)$ unpromoted lances and at least $a-u$ unpromoted lances, silvers and bishops combined. Check both sums against the uncommitted stock. The two lower estimates may spend the same allowance differently. That relaxation can only admit more candidates.
5. Extend prefixes one file at a time. Given the last two masks and the three accumulated counts for transitions, lances and combined pieces, retain only the smallest occupied area. Every constraint on a future extension has the same answer for prefixes with that key. Stop a branch if even one piece per remaining file would exceed the available area.

The program finds no surviving prefix of length nine. This excludes immobility in every case tested. The computation is an executable check of the finite inequalities. The inference from shogi to those inequalities is the argument above.

## Lower bounds

The [checks-only result](OneMoveDefense.md#the-minimum-at-every-king-square) settles every entry equal to seven at the edge or nine in the interior. To handle larger entries we exhibit completions in which the enemy makes either an immediate mate or a move after which all friendly units are blocked.

### How to read the blocked layouts

A string of nine digits gives the column heights $h_0,\ldots,h_8$. Fill each file consecutively upward from the bottom. Thus 5 fills ranks 4 through 8. A height of at least two allows the following recipe. Put

$$b_i=\max(1,h_i-h_{i-1},h_i-h_{i+1})$$

with a missing neighboring height treated as 9. The top $b_i$ cells on file $i$ form its boundary. Fill those cells with forward-only pawns or lances, ordinarily one pawn per file and lances for the rest. Every lower cell has all on-board gold moves blocked, since its level is present in both adjacent files and a blocker stands immediately behind it. If a file of height one occurs, put a silver there. Its adjacent files have height at least two.

All unspecified nonboundary cells can use golds and promoted minors. Reserve fully surrounded bottom squares for any remaining dragons or horses. In the displayed layouts at least four such bottom squares are available except where specified major pieces already reduce the requirement. All remaining attackers can be put in hand apart from their king and any stated attacking man. In the larger specifications all four knights or all four silvers and four major pieces are already committed. Thus no more than six pawns are ever specified, and the boundary uses at most nine more. A pawn already fixed anywhere in a file forbids using another unpromoted pawn there.

Let $p$ count specified unpromoted pawns and $q$ count specified lances, even promoted ones. The usual recipe works if

$$p+q+\sum_i(b_i-1)\le4.$$

This reserves a lance for the ordinary top pawn of every file with a specified pawn and pays for the additional boundary cells. Pawns or lances already serving on the boundary only help. Variations are stated explicitly.

A specified extra piece $z$ can be retained when its entire neighborhood is filled. Its knight jumps are then blocked too, by the downward closure of adjacent files. It can instead be removed when it is above the filled block in its file and the area is at most 37. Put it in place before the enemy move. An attacking gold or promoted pawn takes it vertically from one rank above, or from rank 1 if $z$ is on rank 0. Both squares are outside the filled block. Choose the attacking king on rank 0 or 1 away from the rank, file, nearby steps and diagonals of $z$. A full block has no attacks outside it. In the retained case the attacker simply moves its king sideways on rank 0. All the roofs used here stop at rank 2 or later.

### Side edges at ranks 5 and 6

Assume seven defenders, the king, its five neighbors and one extra man $z$. The neighborhood is compulsory by the vacancy argument. So is either the knight source $(1,y+2)$ or ownership of all four knights.

If $z$ occupies the knight source, use 666543222 at rank 5 and 555432222 at rank 6. There is one boundary cell per file. A duplication of a specified pawn can be avoided with a knight as well as a lance on the first two files. Its jumps land in the block. The six specified non-kings leave enough of the eight lances and knights.

Otherwise all four knights are fixed and $p+q\le2$. Try these lists of profiles from left to right. A profile covers $z$ if it surrounds it or allows its removal under the rule above.

| Rank | Profiles | Remaining square |
| --- | --- | --- |
| 5 | 666333333, 666642222, 776322222, 777432222 | $(2,3)$ |
| 6 | 555333333, 666642222, 555222222 | None |

Each list can be checked by comparing $9-h_i$ with the proposed rank of $z$ and with the neighboring heights. Each profile has at most two extra boundary cells. For $(2,3)$ use 677732222 if $p+q\le1$. Otherwise every specified piece other than the king is a knight, lance or unpromoted pawn. Use 667632222. All moves of $z$ are blocked because it needs no backward diagonal. Thus seven never suffice.

### Interior at ranks 5 and 6

Only the cases with proposed minimum at least ten remain. Consider nine specified defenders, or ten when $(x,y)=(1,6)$.

There are two ways to meet initial safety. Either all eight neighbors are specified, in which case all four knights must be committed because there are two knight sources and at most one extra piece, or a neighbor is missing. A missing orthogonal or lower diagonal accepts a checking promoted pawn. Missing upper diagonals are possible only if all four silvers, both bishops and both rooks are committed. In this latter case the six other neighbors and the two knight sources are required. The attacker retains a knight, so neither source may be vacant. In both cases there are eight required non-kings and at most one extra piece. For a missing neighbor, keep the attacking king where it stood in any admissible completion. It cannot have stood on the tested neighbor. Fill its unoccupied neighboring squares with promoted pawns to preserve its safety against long rays when rearranging the board. At most nine non-kings are specified, so eight pawn shields and a possible pawn checker fit.

For the knight test there are already at least six compulsory neighbors, leaving at most three distant specified men. On ranks 0 through 3 these distant men can occupy or control by short moves at most 27 of the 36 squares. The ring itself can add at most five short-range exclusions there, all on rank 3. Place the attacking king on a remaining square, away from the knight sources on rank 7 or 8, and shield it as above.

For nine defenders we have $p+q\le2$ unless a direct mate is possible. Indeed, if $p+q>2$, all four knights are fixed and at most one rook is fixed. Choose the right side of the king and use offsets relative to it. With both attacking rooks available, put a dragon on $(2,0)$, a rook on $(0,-2)$ and a horse on $(2,-1)$. The horse takes $(1,-1)$, supported by the dragon. The two orthogonal neighbors are pinned. If only one rook is available and the upper neighbor is an unpromoted knight, the same attack works without the rook above. Otherwise put the dragon on $(2,0)$ and a lance on $(0,2)$. A promoted pawn from $(2,1)$ takes $(1,1)$. The upper neighbor cannot jump to retake and the two orthogonal neighbors are pinned. A bishop is available in the first attacks, and a lance is available in the last, by the material count.

Use the following profiles for the nine-piece cases.

| $(x,y)$ | $p+q\le1$ | $p+q=2$ |
| --- | --- | --- |
| $(1,5)$ | 666622222 | 666632121 |
| $(2,5)$ | 666662222 | 666663212 |
| $(2,6)$ | 555552222 | 555552222 |
| $(3,6)$ | 255555432 | 255555432 |
| $(4,6)$ | 235555532 | 235555532 |

Where singleton files occur, at least two ordinary silvers are available. Indeed $p+q=2$ excludes the case using all the silvers and majors, and four knights plus two pawns or lances leave space for at most two fixed silvers. The required non-kings lie in the enclosed part of each profile. The largest profile uses 38 squares. The same 555552222 profile works for nine defenders at $(1,6)$.

### The tenth defender at $(1,6)$

It remains to defeat every choice of the extra defender $z$. All coordinates from here on are absolute.

For $p+q\le4$ the following four profiles have one boundary square per file. They cover every $z$ except $(3,4)$.

| Profile | Area | Newly covered exceptional squares |
| --- | ---: | --- |
| 555543333 | 36 | All except the ten squares covered below and $(3,4)$ |
| 666543222 | 36 | $(0,4),(1,4),(6,6),(7,6),(8,6)$ |
| 555555432 | 39 | $(3,5),(4,5),(4,6),(5,6)$ |
| 566654322 | 39 | $(2,4)$ |

For $z=(3,4)$ and $p+q\le3$ use 556664322. For $p+q=4$ use 555654322 if $z$ lacks backward diagonal movement. If it has such movement, then every other non-king is a knight, lance or unpromoted pawn. Remove $z$ with 555432222. No remaining specified man can reach the resulting hole at $(3,4)$. In particular the guard at $(2,5)$ lacks a backward diagonal step.

Finally suppose $p+q=5$. Four knights and five lances or unpromoted pawns are fixed. No other non-king is specified. There is at least one fixed pawn. The following mating attacks have protected adjacent checking squares. The ring blocks the remaining king moves. Put the attacking king far from the local pieces with any needed promoted-pawn shields.

- **Upper target.** Put a rook on $(1,4)$ and a dragon on $(3,6)$. A horse from $(3,5)$ takes $(2,5)$. Add a promoted pawn on $(2,4)$ to obstruct a possible long lance recapture. The dragon guards the horse and both orthogonal defenders are pinned. This works unless $z$ occupies one of those four attacking squares, occupies $(3,4)$, or is an unpromoted knight on $(1,3)$ or $(3,3)$.
- **Lower target.** A promoted pawn from $(3,7)$ takes $(2,7)$. A dragon on $(3,6)$ supports it and pins $(2,6)$. A rook on $(1,8)$ pins $(1,7)$. Use this attack below only when $(1,5)$ is not an unpromoted knight.
- **Side target.** A promoted pawn from $(3,6)$ takes $(2,6)$, supported by a promoted pawn on $(3,7)$. Bishops at $(3,4)$ and $(3,8)$ pin the diagonal neighbors. The knight on $(1,5)$ cannot retake.

For $z=(2,4)$ use the lower target, switching to the side target when $(1,5)$ holds an unpromoted knight. In either attack $z$ cannot retake. It only remains to handle the other exceptions to the upper target.

The boundary normally lacks exactly one lance. At a file of a fixed pawn, a silver on the boundary can replace the missing lance if the adjacent files have greater height. Its two backward diagonals then have blockers. Each profile below has a single boundary cell per file.

1. If a pawn is fixed on file 0 or 2, use 565654322 with a boundary silver on one such file. A knight $z$ on rank 3 is already a valid boundary piece.
2. Otherwise, if a pawn is fixed on file 1, use 656654322 with a boundary silver on file 1 for $z$ on file 3. For a knight $z$ at $(1,3)$, use 565654322 with that knight itself on the boundary. If $z=(1,4)$ is the pawn, use 555432222. Otherwise, if the guard on $(1,5)$ is an unpromoted pawn, knight or lance, remove $z$ with 545432222. The guard is its own boundary piece. The two neighboring guards have no backward diagonal. In the remaining case $(1,5)$ is a gold mover and the lower target gives mate.
3. If all fixed pawns are on file 3, there is exactly one and it is $z$. Use 555543222 for $(3,4)$, 555432222 for $(3,5)$ and 555454322 for $(3,6)$. In the first two profiles the pawn is its own boundary. In the last put a silver immediately behind it on the boundary.

This exhausts the possibilities. Ten pieces cannot guarantee a reply at $(1,6)$.

## Comparison with Z positions

In Japanese endgame play, [the Japan Shogi Association's description of Z](https://store.shogi.or.jp/view/item/000000002659) asks whether the king escapes immediate forced mate however much material the opponent has in hand. [Ichiro Hiura's book on Z](https://book.mynavi.jp/ec/products/detail/id%3D46375) goes back to 1996. The pieces already on the board matter. Our question varies the entire unspecified board as well as the hands, then asks for a reply through a fixed number of turns, including quiet attacks.

For example, put the defending king at $(0,0)$ and promoted knights at $(1,0),(0,1),(1,1),(1,2)$. With only a distant enemy king on the board, the opponent has no checking drop. But an opponent allowed to place attackers on the board can pin $(1,1)$ with a bishop at $(2,2)$ and bring a promoted pawn from $(2,0)$ to capture $(1,0)$, protected by another at $(2,1)$. The result is immediate mate. Moving the fourth knight to $(2,0)$ gives the [five-piece defense](OneMoveDefense.md#home-corner), which survives one attack in every completion but [can lose to a second](TwoReplies.md#the-knight-source-is-unspecified).

## Verification and scope

Run the calculations from the repository root with the [pinned Lean toolchain](lean-toolchain).

```sh
lake build
lake env lean --run ColumnSearch.lean
lake env lean --run ProfileAudit.lean
```

[ColumnSearch.lean](ColumnSearch.lean) tests the recaptures and necessary occupancy conditions in the upper bound. [ProfileAudit.lean](ProfileAudit.lean) checks the lower-bound layouts on ranks 5 through 8. It tests all extra-square locations, the required boundary pieces, free cells for major pieces and the step and jump destinations of each specified man. When a piece type is unrestricted, it tests all eight adjacent directions and both knight jumps. The first step of a blocked slider is enough.

For the interior mates, occupancy determines all sliding obstructions. The program varies one defender at a time through every allowed type, testing attacks on the opposing king and recaptures of the adjacent checker with [the board rules](Shogi/Board.lean). All remaining king neighbors are friendly. The written proof supplies the material budgets and case splits. Both programs are executable calculations, separate from the kernel proofs for the opening examples.

The lower bounds use explicit completions that may be unreachable. The four- and six-turn results in the [opening study](OneMoveDefense.md) concern cooperative setup. The present classification has no setup requirement and gives no strategy to force a deployment. The [earlier work on one-ply threats](OneMoveDefense.md#related-work-and-credits) considers a specified position. This table and the constructions and lower bounds for rows 1 through 8 are project research.
