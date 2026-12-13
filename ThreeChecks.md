# A third reply after two checks

[MagicaScript](https://github.com/MagicaScript) · December 2026

**Six defenders in a home corner guarantee three board replies when the first two attacks give check. The third attack may be any legal move or drop.** Five defenders fail even against two checks. The same six-piece formation has a single strategy that also guarantees [two replies to unrestricted attacks](TwoReplies.md).

For the strategy below, exactly **63 of 64** triples of checking targets can occur. Three initial positions realize all 63. No two initial positions can do so. The [three-reply theorem](ThreeReplies.md) extends the defense to arbitrary attacks and shows that no six defenders guarantee four replies.

## The six pieces

Use the [ordinary stock and completion conditions](TwoReplies.md#the-question). The opponent chooses the remaining pieces, squares and hands once, then moves first. Each subsequent turn updates that same board and those same hands. The defender must start safe and reply each time with a piece already on the board.

Put Gote's king at $(0,0)$, with Gote advancing toward increasing rank numbers. Horizontal reflection and rotation with color exchange give the other home corners. A horse is a promoted bishop and a dragon a promoted rook.

| Rank | File 0 | File 1 | File 2 |
| --- | --- | --- | --- |
| 0 | King | $a$ horse | Unspecified |
| 1 | $b$ promoted knight | $c$ dragon | $e$ dragon |
| 2 | Unspecified | $d$ horse | Unspecified |

Here the precise assignment of horses and dragons matters to the proof. For [two unrestricted replies](TwoReplies.md#six-suffice) every permutation on $a,c,d,e$ works. The [five-piece mating completions](TwoReplies.md#five-fail-even-against-checks) already prove the lower bound for three replies, even if defending drops are allowed.

## The first two replies

Initially the king's three neighbors and the sole source $d$ of a knight check are friendly. The king is safe. A check has to land on $a,b,c$ or $d$. The four major pieces are all friendly, and a lance from farther away cannot pass $b$.

**First check.** Recapture from $e$ if the check is on $a$ or $d$, and from $d$ if it is on $b$ or $c$. The neighbors $a,b,c$ are again friendly. Square $d$ is friendly or empty. Even a major piece just captured by the opponent is still in hand. Thus a second check also has to land on one of these four targets.

**Second check.** Read the following table by the first and second checking targets. Move the indicated guard onto the second checker.

| First target | Second $a$ | Second $b$ | Second $c$ | Second $d$ |
| --- | --- | --- | --- | --- |
| $a$ or $d$ | $c$ | $a$ | $a$ | $c$ |
| $b$ or $c$ | $e$ | $a$ | $e$ | $e$ |

All these moves are adjacent steps by a promoted major. Each removes the checker, including a possible drop on an empty $d$. The barrier on $b$ remains friendly even if its occupant changes. No enemy rook or bishop survives on the board. The lettered squares are friendly or empty, so the king is safe.

If the first attack is quiet, use the two-reply strategy throughout. If only the second is quiet, the first recapture has left exactly one vacancy on $d$ or $e$, a position covered by the [second-attack argument](TwoReplies.md#answering-the-second-attack). This gives one strategy without advance notice of whether the opponent will keep checking.

## Any third attack

Among $a,c,d,e$ the surviving major pieces occupy one of the following sets.

| First target | Second target | Remaining guards |
| --- | --- | --- |
| $a,d$ | $a,d$ | $a,d$ |
| $a,d$ | $b,c$ | $c,d$ |
| $b,c$ | $a,c$ | $a,c$ |
| $b,c$ | $b$ | $c,e$ |
| $b,c$ | $d$ | $a,c,d$ |

The last row occurs because the second attack lands on the vacancy made by the first reply.

### An attack on a letter

Recapture on the landing square. For $b,c,e$ an adjacent guard always exists. For $a,d$ use $c$ or $e$ if either remains. A legal attacking king cannot occupy a guarded destination.

When only $a,d$ remain, a dragon can slide between them through the vacant $c$. Different first and second targets in this row leave dragons on both squares. If both earlier checks hit the same target, only that square now holds a dragon. Its counterpart still holds a horse. Two cases require a different reply.

- **Three arrivals on $a$.** Each takes the defender there. The only possible origins are $(2,0)$ for a gold mover and $(0,2),(2,2)$ for unpromoted knights. The other adjacent sources are friendly or empty, $d$ blocks any distant lance, and the opponent has no major piece on the board before each capture. The three origins must be distinct. No intervening move can refill one. All three are now empty, so the king can take the last attacker on $a$.
- **Three arrivals on $d$.** A checking arrival there must be an unpromoted knight. Each arrival is a capture, and the two checking captures already used both possible origins $(0,4),(2,4)$. A third check on $d$ is impossible. If a third piece takes $d$ quietly, move the horse from $a$ to the empty $c$. The enemy has no major piece on the board and $b$ still stops any lance.

Every other recapture keeps $b$ occupied and removes the only possible new hostile major piece. There is no surviving attacker on a letter.

### An attack outside the letters

The enemy could now drop a captured rook or bishop. Use the landing square to choose a blocker. If it lies on rank 0, keep or put a defender on $a$. Otherwise keep or put a defender on $c$. Together with $b$ these choices block the only possible line from that landing square to the king.

Move a surviving guard to a vacant square among $a,c,d,e$. If the chosen blocker square is vacant, move onto it. The sole nonadjacent pair is $a,d$, and there are at least two guards, so an adjacent guard exists. If the blocker square is occupied, move a different guard. With two vacancies each guard can reach at least one. With one vacancy it is $e$, adjacent to all three guards.

This supplies a board move even against a quiet drop. The old and new vacancies never put an enemy on a letter. This proves the third reply.

## Exactly 63 checking triples

For three consecutive checks record a word over $a,b,c,d$. Use the landing square of each check, except that a distant third check is recorded by the square where it can be blocked, $a$ or $c$. The proof above excludes $ddd$.

In fact all 63 other words occur with **direct** checks. The following three completions suffice. In each, give Sente a king at $(8,5)$ and lances at $(0,5),(1,4)$. Add the Sente pieces in the indicated row. All unlisted non-kings go in Sente's hand. Sente moves first.

| Completion | Promoted pawns | Unpromoted knights | Legal direct lines | Distinct words |
| --- | --- | --- | ---: | ---: |
| I | $(2,0),(0,2),(2,2)$ | $(1,3),(2,3),(2,4)$ | 327 | 47 |
| II | $(2,0),(0,2)$ | $(2,2),(0,4),(2,4)$ | 171 | 40 |
| III | $(2,0)$ | $(0,2),(2,2),(2,4)$ | 80 | 12 |

Count distinct attack triples, including promotion choices, with the first two replies fixed. The rows overlap. Their union contains 63 words.

For example, in completion III the knights take $a$ successively and promote. The promoted pawn then takes $a$. The king takes it back. In USI notation the six plies are

```text
7c8a+ 7b8a 9c8a+ 8b8a 7a8a 9a8a
```

### Why two completions cannot suffice

It is enough to consider $aaa,dda,dcc,aad,caa$. In these words all three checks must take occupied targets. The first two replies force this, so even the third check cannot be a drop or a distant check. Each of the three attackers must leave a distinct original square.

Write $u=(2,0),v=(0,2),w=(2,2)$. The possible sources for these five words are as follows.

| Target | Possible original attackers |
| --- | --- |
| $a$ | A gold mover on $u$, or a knight on $v,w$ |
| $c$ | A silver on $u$, a gold mover or silver on $v,w$, or a knight on $(0,3),(2,3)$ |
| $d$ | A knight on $(0,4),(2,4)$ |

Here “knight” and “silver” mean unpromoted pieces. A gold mover is a gold or a promoted minor. On the relevant turns $c$ or $d$ blocks a lance aimed at $a$, and $d$ blocks a lance aimed at $c$. The attacking king cannot step next to the defending king. At any one of $u,v,w$ the roles for hitting $a$ and $c$ are disjoint.

Suppose two completions $U,V$ cover the five words. Let $U$ realize $aaa$. It needs a gold mover on $u$ and knights on both $v,w$. The promoted knight on $b$ leaves at most **three** attacking knights in total.

1. $U$ cannot supply the two further knights for $dda$. Thus $V$ has both knights aimed at $d$.
2. $U$ cannot realize $dcc$ either. It has no $c$ attacker on $u,v,w$ and only one knight left for all other origins. Hence $V$ must supply two distinct $c$ attackers.
3. $V$ cannot also supply two $a$ attackers. They would require a gold mover on $u$ and its last knight on $v$ or $w$. That leaves at most one $c$ attacker.
4. Consequently $U$ must realize both $aad$ and $caa$. Its last knight would have to stand at a $d$ source and a $c$ source in the same initial position. Those sets are disjoint.

This contradicts the two-completion assumption.

## Verification and scope

The [Lean proofs](Shogi/Formations/Corner/Checks.lean) use the same [move and drop rules](Shogi/Board.lean) as the full game model.

- `Shogi.Corner.Three.start_iff` identifies the six specified squares exactly. The [guard calculations](Shogi/Formations/Corner/Checks/Geometry.lean), [outside moves](Shogi/Formations/Corner/Checks/Lines.lean) and [origin arguments](Shogi/Formations/Corner/Checks/Sources.lean) justify the policy.
- `Shogi.Corner.Three.two_checks_then_any` verifies three board replies when the first two attacks check. The only initial restrictions are the six pieces, Sente to move and no hostile rook or bishop on the board. Ordinary kings are required after each attack. No bounds on hand sizes or other piece counts enter this proof.
- `Shogi.Corner.Three.combined_replies` gives the single strategy for both guarantees. It uses the [placement hypotheses](TwoReplies.md#verification-and-scope) for the initial state and after the first two attacks, since a quiet attack can require the intact-formation mobility proof.
- [CheckingWords.lean](CheckingWords.lean) is an executable check of the three completions and all direct checking lines in the table. It verifies the stock, both kings, each check, the prescribed replies and the existence of a final recapture. The minimum of three completions follows from the written five-word argument.

```sh
lake build Shogi.Formations.Corner.Checks
lake env lean --run CheckingWords.lean
```

The result concerns local replies from an adversarial completion, without a reachability requirement. The extra reply is conditional on both early checks. The target counts refer to this particular strategy. For related fixed-position mate tests and the distinction from arbitrary hands, see [the comparison in the two-reply study](TwoReplies.md#related-work).
