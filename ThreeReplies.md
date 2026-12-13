# Exactly three replies from six corner defenders

[MagicaScript](https://github.com/MagicaScript) · December 2026

**Six friendly pieces guarantee three board replies from a home corner, even when any or all attacks are quiet. No six guarantee four.** Given any six-piece specification that keeps its king safe, the opponent can arrange the rest of the material and force mate in at most four checks on one square. Allowing defending drops does not help.

The [five-piece mating constructions](TwoReplies.md#five-fail-even-against-checks) already rule out five for two replies. Thus the exact home-corner minima for one, two and three replies are **5, 6, 6**.

Use the [ordinary completion conditions](TwoReplies.md#the-question). Fix precisely the six defenders of [the three-check strategy](ThreeChecks.md). Put Gote's king at $(0,0)$ and let Gote advance toward increasing ranks. Leave $u,v,w$ and every other unoccupied square unspecified. A horse is a promoted bishop and a dragon a promoted rook.

| Rank | File 0 | File 1 | File 2 |
| --- | --- | --- | --- |
| 0 | King | $a$ horse | $u$ |
| 1 | $b$ promoted knight | $c$ dragon | $e$ dragon |
| 2 | $v$ | $d$ horse | $w$ |

Letters always denote squares. The only checking knight source is $d$. When $b$ is vacant, a defender on $v$ still stops a distant lance. All four promoted majors are initially friendly. Only a captured major can later be used against the king.

## Six defenders suffice

### First reply

A **guard** is a promoted major on $a,c,d,e$ or, later, $v$. Three patterns suffice. The table records only the information needed about $a,b,c,d,e,v$.

| Pattern | Guards | Lance barrier | Other marked squares |
| --- | --- | --- | --- |
| I | $a,c,d$ | $b$ | $e$ empty |
| II | $a,c,e$ | $b$ | $d$ empty |
| III | $a,c,e$ | $v$ | $b$ empty, $d$ hostile but harmless |

An enemy on $d$ is **harmless** when it is not an unpromoted knight. It cannot attack the corner king without moving. That property persists until it moves or is captured. In I and II ignore $v$, which can have either owner or stand empty.

**If the attack lands on a letter $a,b,c,d,e$**, recapture from $e$ for $a,d$ and from $d$ for $b,c,e$. The result is I or II. Use the following exception for $d$.

**If the capture on $d$ is quiet and $v$ is not friendly**, leave the harmless intruder alone. Advance the promoted knight from $b$ to $v$, capturing there if necessary. The barrier against lances remains in place. The enemy has no major on the board. This gives III.

**If the attack lands elsewhere**, all six pieces survive. If $v$ or $w$ is not friendly, take a step from $d$ to one of those available squares, obtaining II. Otherwise, if $u$ is not friendly, move from $e$ to $u$, obtaining I. These steps keep the barrier in place. A legal attacking king cannot stand on a controlled destination.

If $u,v,w$ are all friendly, use the [intact-mobility argument](TwoReplies.md#why-the-intact-formation-always-has-a-move) to find a board move. The king and the men on $a,b,c$ are blocked. A departure from $d$ gives II. A departure from $e$ gives I. In the remaining case the move preserves the entire formation, and the two-reply theorem applies again. In particular, whenever an outside attack leads to I, all of $u,v,w$ are friendly after the reply.

In all patterns no enemy major is on the board. In II no enemy bishop is in hand either. The first attack leading to II could take a promoted knight, a dragon or an outside piece. Both horses survive.

### Second reply

In the following table a letter means to move that guard to the square the attacker landed on. An explicit arrow gives the actual move instead. In I and II an arrival on $v$ is classified as outside.

| Pattern | $a$ | $b$ | $c$ | $d$ | $e$ | $v$ | Outside |
| --- | --- | --- | --- | --- | --- | --- | --- |
| I | $c$ | $a$ | $a$ | $c$ | $d$ | Outside | $d\to e$ |
| II | $e$ | $a$ | $e$ | $e$ | $a$ | Outside | $e\to d$ |
| III | $e$ | $v$ | $e$ | Impossible | $a$ | $c$ | $v\to b$ |

There is one exception. For **any quiet arrival on $d$ in I**, play $a\to e$ instead. The arrival on $d$ is harmless. In III the attacker already occupies $d$ and cannot land there.

On the outside branches all three neighbors of the king are now friendly. Any newly dropped major is therefore harmless for the moment. On all other branches the reply removes the arriving piece, except the harmless capture on $d$. The barrier remains on $b$ or $v$. The king is safe.

### Third reply

Guard sets below omit the barrier on $b$. When $b$ stands empty we explicitly include $v$. A subscript $v$ denotes the promoted knight on that square. The sets are obtained directly from the second-reply table.

| Guards | May an enemy major already be on the board? | Reply to an outside move |
| --- | --- | --- |
| $a,c,e$ | At most one | $e\to d$ |
| $a,c,d$ | At most one rook | $d\to e$ |
| $a,c$ | No | $c\to e$ if the attack landed on rank 0, $a\to e$ otherwise |
| $c,e$ | No | $e\to a$ |
| $c,d$ | No | $c\to a$ if the attack landed on rank 0, $d\to e$ otherwise |
| $a,d$ | No | $d\to c$ |
| $(a,c)_v$ | No | $v\to b$ |
| $(c,e)_v$ | No | $e\to a$ |
| $a,e,v$ | No | $e\to c$ |

For the last three rows, $b$ is vacant and $v$ is part of the formation. In the other rows an attack on $v$ counts as outside. An outside move can put a hostile major on the board. Each indicated reply maintains the lance barrier and either holds the entire adjacent ring or blocks the only line to the new arrival. In the first row $d$ may contain a harmless intruder. The move takes it if still present.

For an arrival on $a,b,c,d,e$, recapture with an adjacent guard. A legal attacking king cannot occupy that square. The last three rows also need to address an attack on $v$.

- With $a,c,e$, the earlier hostile major can pin at most one of $a,c$. Choose the pair $c,e$ when the major lies on rank 0 and $a,e$ otherwise. Each pair guards all five squares without opening the old line. With $a,c,d$, use $c,d$ to avoid exposing any existing rook.
- The pairs $a,c$, $c,e$, $c,d$ each guard all five squares. When $v$ is the barrier and the attack lands there, use $c$ to take it and renew the barrier.
- With $a,e,v$, the pair $a,e$ guards all five squares. If $v$ is taken, interpose $a\to b$. No hostile major is on the board after this capture.
- With $a,d$, either guard can reach $b,c,e$. For an attack on $a$ or $d$, use the opposite guard if it is a dragon. It slides through the empty $c$.

Each recapture removes any newly arrived hostile major and leaves no checking knight. It preserves the barrier or restores one on the same move. It remains to treat $a,d$ when the opposite guard is a horse.

### The last two exceptions

Only I can give the guard pair $a,d$, and the second attack must have landed on one of the two. The second reply brought the dragon from $c$ to that square, so a third attack needs special treatment only when it repeats the second target.

**Two further attacks on $a$.** If the first attack hit $d$, the guard on $d$ is a dragon. If the first move was outside, $u,v,w$ were all friendly, leaving no attacker that could reach $a$. The remaining case is three captures on $a$. They exhaust the origins $u,v,w$, so the king can take the last checker as in [the three-check proof](ThreeChecks.md#an-attack-on-a-letter).

**Two further attacks on $d$.** If the first attack hit $a$, the guard on $a$ is a dragon. If the first move was outside or was a quiet capture on $d$, the square $v$ is friendly. The promoted knight on $b$ can therefore take the last attacker on $d$ without exposing a lance. Otherwise the first two captures on $d$ gave check, using both possible knight origins. A third capture there must be quiet. Move the horse from $a$ to $c$.

This gives a board reply to every legal third attack.

## Four checks defeat every six

Give the attacker the choice of completion. By the [vacancy argument](OneMoveDefense.md#vacancies), the six specified pieces must include the king and defenders at $a,b,c$. The two remaining defenders must include $d$ unless all four knights are committed to the defense.

The attacker gives every check by capturing on **$c$**. Use the following names for possible sources.

| Rank | File 0 | File 1 | File 2 | File 3 |
| --- | --- | --- | --- | --- |
| 0 | King | $a$ | $u$ | |
| 1 | $b$ | $c$ | $e$ | $x$ |
| 2 | $v$ | $d$ | $w$ | |
| 3 | $p$ | $q$ | $r$ | $y$ |
| 4 | $f$ | $j$ | | |

When called for, the ordinary attackers are promoted pawns on $v,w,e$, a silver on $u$ and unpromoted knights on $p,r$. Other pieces are specified below. Promote every unpromoted attacker when it takes on $c$. All the arrivals then check the king, cover $a$ and $b$, and cannot be blocked. Each is protected by the next attacker or by a final supporting piece. The king cannot escape, and the only possible reply is a board capture on $c$.

There are four other defenders besides the king and the first victim. Each can take on $c$ at most once. Our constructions prevent at least one of the four from doing so. This is enough. With at most three recaptures, four protected checks force mate.

### Why one defender must stay

Place a hostile lance or rook farther down file 0 than $b$. If $v$ is fixed, at least one of the two defenders on $b,v$ must stay on that file. If $v$ holds an attacking promoted pawn, move that pawn first. Usually $b$ is now pinned. In one construction the file opens only on the second check. If $b$ has already moved, the uncovered file gives a second line of check. No capture on $c$ then saves the king.

Sometimes a fixed defender blocks this plan by occupying $p$ or $f$. Neither can reach $c$ by any defending move. The same is true of $r$. In these cases the bound of three recaptures holds without a pin.

### When $d$ is fixed

Write $z$ for the last fixed defender. Count a knight as available if the defender has not fixed it in either promotion state. Omit any proposed source occupied by $z$.

**At least two knights available.** Use the source order $v,p,u,w,e,r$.

At least five remain, including the final support. If the defender has used all four silvers, put a bishop on $u$ instead. Place a lance on $f$, using a rook if the defender has used all four lances. The six pieces contain just five non-kings, so these substitutions always exist. Omit the pin if $z$ is on $p$ or $f$. Otherwise the first two captures clear any attacking pieces between the pinning piece and $b$.

**At most one knight available.** The defender has committed at least three knights, leaving at least two lances and two silvers available. Use the order $v,u,w,e$, with one final source appended as follows.

- With one knight, put it on $r$, or on $p$ if $z=r$.
- With no knight, at least one rook and one bishop are available. Put a rook on $x$, behind the promoted pawn on $e$. If $z$ occupies either $x$ or $e$, put a bishop on $y$ behind the promoted pawn on $w$ instead.

Place a lance on $p$ unless that square is occupied. If the lance is omitted, $z=p$ or $z=r$, and that defender cannot recapture.

If all five sources are present, the fifth protects the fourth. If one of $v,u,w,e$ was omitted, add a second lance on $q$. In this case the fourth attack is reached only if the defender from $d$ has already recaptured. Indeed, file 0 keeps at least one of $b,v$ in place when both are defenders, and keeps $b$ in place otherwise. The three recaptures must therefore have used $d$. The lance on $q$ now protects $c$ through the vacated $d$.

### When $d$ is free

All four knights are committed. At least one rook, one bishop, three lances and three silvers remain available. There are two additional fixed defenders outside $a,b,c$. Use the available members of $v,u,w,e$ in that order, then a lance from $d$. Place a pinning lance on $p$ unless that square holds a defender.

If fewer than five sources are present, append a lance from $q$ behind the one on $d$, provided $q$ is free. At most one more source is now needed. Use the first available option.

1. A rook on $x$ behind the pawn on $e$.
2. A bishop on $y$ behind the pawn on $w$.
3. A rook on $j$ behind both lances.

To see that one option works, consider the missing sources. If just one of $v,u,w,e$ was missing and $q$ was blocked, at least one of the first two lines is free. If two of $v,u,w,e$ were missing, then $q,x,y,j$ are all free. When both $e,w$ are missing, the first four attacks come from $v,u,d,q$ and the rook on $j$ protects the last capture. This supplies five sources, including a supporter for the fourth check.

### Completing the position

Put the attacking king on a rank from 6 through 8. Avoid either extra defender's square, its eight neighboring squares and its two possible knight destinations. There are 27 candidate squares and at most 22 exclusions. Fill its adjacent squares with attacking promoted pawns to stop distant rays. These shields are all on ranks 5 through 8, clear of every attacking source. They cannot interfere with a defending capture except by blocking it.

At most five pawns were specified, three used for the local captures and eight needed for the shields. Put all unused pieces in the attacker's hand. Both kings are initially safe. Every defender who moves must land on $c$, so the attacking king stays safe. The entire construction is legal under the [completion conditions](OneMoveDefense.md#rules-and-quantifiers).

## Verification and scope

[The upper theorem](Shogi/Formations/Corner/Free.lean) `Shogi.Corner.Free.three_board_replies` quantifies over three actual moves or drops using `play?`. The responses are ordinary board moves chosen in turn order. The assumptions are the six-piece formation, Sente to move, the [placement restrictions](TwoReplies.md#verification-and-scope) initially and after each attack, and no bishop in the attacking hand initially. The last condition follows from both bishops being fixed as horses.

[The reply table](Shogi/Formations/Corner/Free/Routes.lean) checks the ordinary second and third responses in the Lean kernel. The first reply to an attack outside the formation uses the intact-mobility proof. For repeated checking targets the proof uses [the earlier two-check theorem](ThreeChecks.md#verification-and-scope).

[FourthAttack.lean](FourthAttack.lean) audits the lower construction. It grants every defender the combined movement of a dragon and horse when taking on $c$. The lemma `all_recaptures_covered` verifies in the kernel that this includes every ordinary capture on $c$ for Gote. After each capture only occupancy matters, since the attacker takes the new occupant on the next turn. The distant king's pawn shields are omitted in the audit, granting the defender any extra long recaptures.

| Fixed squares | Source plans | Terminal branches |
| --- | ---: | ---: |
| Including $d$ | 380 | 1,155 |
| Omitting $d$ | 2,850 | 3,463 |
| Total | 3,230 | 4,618 |

The first row uses five material cases for each of the 76 extra squares. With two available knights the choices for the attacker on $u$ and the pinning piece on $f$ are silver and lance, bishop and lance, or silver and rook. The other two cases use one available knight or none. The second uses all unordered pairs of those squares. The attack sweep is an executable check of the written lower proof. The counts measure abstract response branches, without distinguishing promotion choices or individual defender identities.

```sh
lake build Shogi.Formations.Corner.Free
lake env lean --run FourthAttack.lean
```

These are local guarantees for arbitrary completions, without a setup requirement. The fourth-attack argument gives a lower bound of seven defenders for four replies. The [earlier discussion](TwoReplies.md#related-work) compares fixed-position mate detection and arbitrary opposing hands.
