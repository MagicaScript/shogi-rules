# One-move defense on the two farthest ranks

[MagicaScript](https://github.com/MagicaScript) · December 2026

This proves the last two rows of the [table for all 81 squares](ReplyMinimum.md). How many friendly pieces suffice when the king has reached the far end of the board? Here every legal enemy move must leave a legal **board** reply, even if the enemy move gives no check. The possibility of immobilization changes three of the four answers.

Keep the [one-move defense definitions](OneMoveDefense.md#rules-and-quantifiers). Number files and ranks from 0 through 8. The defender advances toward increasing ranks. A specification fixes friendly pieces, including the king, and no empty squares. The rest of the material can be arranged adversarially under ordinary stock and placement restrictions with the attacking king safe. The defending king must start safe in every completion.

| Defending king | Minimum for checking moves | Minimum for all moves |
| --- | ---: | ---: |
| Rank 8, corner | 4 | **6** |
| Rank 8, noncorner | 6 | **8** |
| Rank 7, side edge | 6 | **8** |
| Rank 7, interior | 9 | **9** |

The middle column is the [checking-move classification](OneMoveDefense.md#the-minimum-at-every-king-square). The proofs below use two features of [standard shogi](https://www.shogi.or.jp/match/taikyoku_rules/). A promoted silver or knight moves like a gold. A dragon or horse can move to any adjacent square. In all constructions, a distant attacking king with promoted-pawn shields provides a completion.

## Why the edge needs two more pieces

Let $d$ be the number of neighbors of the king. The proposed minimum on these edges is $d+3$. Suppose at most $d+2$ pieces are specified. Since this is at most seven pieces, every neighbor must be filled by the [vacancy argument](OneMoveDefense.md#vacancies). We have the king, all its neighbors, and at most one extra piece $z$. All the neighbors lie on ranks 6, 7 or 8.

We can make every friendly unit immobile. Fill ranks 5 through 8 with defenders. Normally the top of each file in this block is an unpromoted pawn, lance or knight. It can move only farther into the block. Every piece on ranks 6 through 8 has all its on-board step and jump targets occupied by friends. This also blocks longer moves.

- If $z$ is absent or on ranks 6 through 8, this construction works as stated. Put the attacking king on rank 0 and move it one square sideways.
- If $z$ is on rank 5, add friendly pieces on rank 4 on its file and the neighboring files that exist. Put the forward-only pieces at these new tops instead. On rank 5 directly below them, use gold movers around the specified $z$. Their backward step is blocked, and every possible backward step of $z$ is blocked too. The defender now needs at most 39 pieces, leaving room for the attacking king to make the same quiet move.
- If $z$ is on ranks 0 through 4, the attacker captures it with a gold or promoted pawn from the same file one rank nearer rank 0, or from rank 1 when $z$ is on rank 0. The attacker can place its king on rank 0 or 1, off the rank of $z$, at least two files away and off its diagonals. This avoids all of $z$'s controls and leaves the capture unobstructed. The four filled ranks are untouched.

The stock works for every specification. Let $p$ count the files with a specified unpromoted pawn and $q$ the specified lances and knights, including promoted ones. Then $p+q\le6$. The eight lances and knights leave enough for a top on each of the $p$ files. On the remaining files use pawns. At least twelve pawns remain before assigning those tops. Fill the at most two rank-5 squares beside a raised $z$ with golds or promoted minor pieces. The rest of the block can use any available pieces, promoting them as needed. No file requires two unpromoted pawns.

The enemy has made a legal move, the defending king is safe, and every defending piece is blocked. This proves the edge lower bounds. [ProfileAudit.lean](ProfileAudit.lean) checks the geometry of the blocks for every location of the extra piece.

## Edge constructions

For a noncorner king on rank 8 or a king on a side edge of rank 7, put two dragons, two horses and a promoted knight on its five neighbors. Put two more promoted knights at $(4,0)$ and $(5,0)$. There are no enemy rooks or bishops. There is no space for a lance beyond the forward neighbor or for a checking knight. Every neighbor has an orthogonally adjacent guard inside this ring.

For a corner, reflect the board to put the king at $(0,8)$. Put a dragon at $(1,8)$ and horses at $(0,7)$ and $(1,7)$. Use the same distant pair of promoted knights. The horse on $(1,7)$ cannot be pinned because both bishops are committed. It retakes on either orthogonal neighbor. If the horse itself is captured, at most one of the two orthogonal defenders can be pinned because only one rook remains. The other recaptures.

In both constructions the distant knights recapture for one another. A capture of any specified non-king therefore admits a legal board reply, whether or not it checks.

### Counting if every specified piece survives

Assume there is no legal board move after an enemy move leaving all specified pieces intact. Call a square filled if occupied by a defender. No unpinned defender can have a geometrically available step or jump to an unfilled square. An enemy king cannot be on a square under such control after a legal move.

In the corner construction, the two orthogonal neighbors can move straight outward along their own potential pin lines. Thus $(2,8)$ and $(0,6)$ must be filled. These blockers remove both possible pins, and the dragon and horse also force $(2,7)$ and $(1,6)$ filled. The counts in files 0, 1 and 2 are at least 3, 3 and 2.

The two distant promoted knights force ranks 0 and 1 of files 3 through 6 filled by their horizontal and forward moves. Call these the four central files. A transition down any file from filled to unfilled requires an unpromoted knight. Both bishops are already horses, and every other non-king has a one-square forward move. The square ahead of the king, if one exists, is filled. There are at most two transitions in the corner construction and one in the noncorner construction.

Consequently some central file is full. The entire bottom rank must also be filled. A friendly bottom piece needs the next file's bottom square occupied if it can move horizontally. Otherwise it must be a silver, which needs a blocker diagonally backward on rank 7 in that file. Such a blocker forces the square below it filled because knights cannot remain unpromoted on rank 7. A king already has every neighbor filled.

If all four central files are full, we already need $36+5=41$ defenders. For the other cases use the following elementary count. When all remaining unpromoted knights have been used at transitions, a run of $m\ge2$ unfilled squares beside a full file forces pawns or lances in that full file beside the run. Each such square lacks both a horizontal blocker and at least one diagonal blocker. A file has at most one unpromoted pawn. Thus $m\le1+\ell$ where $\ell$ is the number of lances on that full file. This also holds for $m\le1$.

In a stretch of files with no transitions or unpromoted knights, each file is filled from its first occupied square down. If $h_i$ counts its filled squares and $\ell_i$ its unpromoted lances, the same run count gives
$$h_j\ge h_i-1-\ell_i$$
for the adjacent file $j$. Starting at a full file, the next three heights are therefore at least $4,3,2$, using the total budget of four lances.

**One incomplete central file.** Each central file contains at least three defenders, on ranks 0, 1 and 8. In the corner case three full files plus those three and the ten known squares in the other five files give at least 40. In the noncorner case the sole unpromoted knight is at the transition. At least one outside end of the central block is full. The two files beyond that end have heights at least 4 and 3. The other three outside files have a bottom piece each, again giving at least $27+3+7+3=40$.

**Two incomplete central files.** Only the corner case allows this. The two knights have been used, each incomplete file has one gap and all other files have no transitions. Write $m_i=9-h_i$.

For incomplete pairs $(3,5),(3,6),(4,5),(4,6)$, each gap can be charged to its own distinct full central neighbor. Respectively take the pairs of full neighbors $(4,6),(4,5),(3,6),(3,5)$. Thus the two gaps total at most $2+4=6$ and the central files contribute at least 30. The other files contribute ten.

For $(3,4)$, file 5 uses at least $m_4-1$ lances. The full file 6 and the remaining lance budget give $h_7+h_8\ge 7+2(m_4-1)$. The central files contribute at least $30-m_4$ because $m_3\le6$. The three left files contribute eight.

For $(5,6)$, file 4 uses at least $m_5-1$ lances. From full file 3, the leftward bound gives $h_2+h_1+h_0\ge9+3(m_5-1)$. The central files contribute at least $30-m_5$. The other two files contribute at least two, for a total of at least $38+2m_5\ge40$.

Every case leaves no room for the attacking king.

## The nine-piece interior construction on rank 7

The minimum of nine for checking moves already supplies the lower bound. To keep the same count for all moves, leave both upper diagonal neighbors **unspecified**. No enemy silver, rook or bishop will remain to occupy them.

Put the king at $(x,7)$, $1\le x\le7$. Reflect horizontally if needed so $x\le4$.

- Put the two dragons at $(x-1,7)$ and $(x+1,7)$.
- Put promoted silvers at $(x,6)$ and the three squares $(x-1,8),(x,8),(x+1,8)$.
- Put the two horses at $(5,0)$ and $(6,0)$.

All four silvers and all four major pieces are committed. An enemy gold mover on an unspecified upper diagonal could not attack diagonally backward. A knight cannot check from beyond rank 8. A lance can check only by occupying the forward neighbor. Opposing kings cannot be adjacent. Thus the king starts safe.

The horses defend one another. Either dragon can retake on the upper neighbor, the promoted silver above the king can retake on either side, and the dragons and bottom promoted silvers cover the lower three. No enemy long pin is possible. This handles every capture of a specified piece.

### A short count with knight jumps

Assume every specified piece remains and no reply exists. Every bottom unit can move horizontally and straight backward. Both bottom ranks must therefore be full. The two dragons require at least five filled squares on rank 6 if $x\ge2$ and at least four if $x=1$. The silver on rank 6 requires $(x,5)$ filled. The horses require files 4 through 7 filled on ranks 0 and 1.

Starting from those four filled squares on rank 1, follow only forced forward steps and knight jumps. Through rank 5 each filled square below the starting row contributes to our count once, regardless of how many paths reached it.

Let $R_1=\{4,5,6,7\}$ and let $J_i$ be the files of unpromoted knights among the tracked squares $R_i$ on rank $i$. Let $N(J)$ be the files immediately beside elements of $J$, discarding off-board files. Set $J_0=\varnothing$ and propagate
$$R_{i+1}=(R_i\setminus J_i)\cup N(J_{i-1}),\qquad 1\le i\le4.$$
This follows because every other defending man can step forward. The four sets of knights have total size at most four.

The recurrence forces at least **nine** tracked squares on ranks 2 through 5. A small arithmetic check is given below. Each tracked square on rank 5 has file at least 2 because four ranks permit at most two jumps from a starting file at least 4. If $x=1$, the forced square $(1,5)$ is therefore additional.

The total is at least $18+5+8+9=40$ when $x\ge2$ and $18+4+1+8+9=40$ when $x=1$. This completes the proof.

### Checking the nine-square estimate

Write $t,u,v,w$ for the numbers of knights on the four tracked ranks and $a,b,c,d$ for the sizes of $R_2,R_3,R_4,R_5$. Put $g(0)=0$ and $g(j)=j+1$ for positive $j$. The jump sources on the first two ranks belong to files 4 through 7. Shifting them left and right contributes at least $g(j)$ distinct files. On the third tracked rank all files are at least 3, so shifting left alone gives $v$ distinct files. Consequently
$$a=4-t,\quad b\ge\max(a-u,g(t)),\quad c\ge\max(b-v,g(u)),\quad d\ge\max(c-w,v).$$

Substitute nonnegative $t,u,v,w$ with sum at most four. Since the bounds decrease with $w$, take $w=4-t-u-v$. The only triples $(t,u,v)$ for which these inequalities alone give less than nine are $(1,1,0),(1,1,1),(2,0,1),(2,0,2)$.

- In the first two cases we need only inspect $b=2$. The first knight must have been on file 5 or 6. Otherwise one of its jumps is outside the two surviving files. For file 5 the second knight was on 7 and $R_3=\{4,6\}$. For file 6 it was on 4 and $R_3=\{5,7\}$. If $v=0$, the second knight's jumps and the two continuations give $c\ge3$ and $d\ge1$. If $v=1$, that knight has both jumps on the board, so $d\ge2$.
- In the last two cases we need only inspect $b=3$. The first two knights must have been two files apart. All three files in $R_3$ therefore have the same parity. At least one of them advances twice, while the $v$ knights from rank 3 jump to at least $v$ files of the opposite parity. Thus $d\ge v+1$.

Each refinement gives $a+b+c+d\ge9$.

## Scope

The constructions certify a single reply under arbitrary material completion. They use the original board stock and the same admissibility conditions as the [earlier study](OneMoveDefense.md). No reachability assumption is made. The numerical minima in this note concern ranks 7 and 8.
