# What is the value of standard shogi?

**[Four of your own moves](OneMoveDefense.md) suffice to build a one-move defense against every rearrangement of the remaining material.** With cooperative play, either side can reach such a formation. Three moves cannot suffice. If both players avoid captures during setup, [the minimum rises to six](CaptureFreeDefense.md).

**Without a setup requirement, five to eleven friendly pieces suffice, depending on the king square.** The [table of exact minima](ReplyMinimum.md) covers all 81 squares. It requires a safe king and an ordinary board reply to every enemy move, including quiet moves and drops. The [earlier formula](OneMoveDefense.md#the-minimum-at-every-king-square) requires replies only to checks. A quiet move can immobilize an otherwise safe defense.

**In a home corner, [six defenders guarantee exactly three replies](ThreeReplies.md).** The opponent arranges the remaining pieces once. All three attacks may be quiet moves or drops. Against any six-piece specification that keeps its king safe, some arrangement allows mate within four checks, all on one square. The [two-reply proof](TwoReplies.md) allows any permutation of the four major pieces. The [checking strategy](ThreeChecks.md) realizes 63 of 64 target triples from just three initial positions.

**The initial value remains open in both models.** This project gives two precise questions about the normal 9 × 9 start and verifies structural results in Lean 4. In particular, **unlimited replays with seats reversed preserve the value of the first board** when replays reset the game and infinite play is neutral. This holds even when each player's strategy can use the full history of previous rounds.

The models separate the board rules from tournament scheduling, technical failures and clocks. They use the [Japan Shogi Association rules](https://www.shogi.or.jp/match/taikyoku_rules/) (JSA) and the Japanese text of the [36th World Computer Shogi Championship rules](https://www.computer-shogi.org/wcsc36/rule.pdf) (WCSC36).

## Two open questions

For each of the following predicates in [Shogi.lean](Shogi.lean), identify a **specific** result and prove the predicate for that result.

| Lean predicate | Game |
| --- | --- |
| `Shogi.ChampionshipOutcome result` | WCSC36, one board, at most 320 plies |
| `Shogi.AssociationOutcome result` | JSA, one board, immediate repetition adjudication and no negotiated endings |

The possible results are `.win .sente`, `.win .gote`, and `.neutral`. Sente moves first. A win means a strategy against every reply. Neutral means that each player can avoid defeat. Under WCSC36 it is a draw. In the JSA board model it represents a replay.

The questions have a long history. [Yosuke Yasuda's 2013 discussion](https://toyokeizai.net/articles/-/14213?page=4) distinguishes existence of a value from finding it. The [NLI Research Institute's 2017 survey](https://www.nli-research.co.jp/files/topics/55940_ext_18_0.pdf) describes the open problem. Neither source supplies these precise rule choices.

## Board rules

A ply consists of one move or drop. The two hands begin empty. Squares run from zero at 9a to 80 at 1i, row by row from Gote's side. [Board.lean](Shogi/Board.lean) implements JSA articles 2–5 and the movement restrictions of article 10.

- Movement respects friendly occupancy, sliding obstructions and direction. A captured piece enters the capturer's hand unpromoted. The kings stay on the board.
- A move touching the opposing three ranks may promote an eligible piece. Leaving a pawn, lance or knight unpromoted on a dead rank is illegal. Promotion choices are distinct moves.
- Drops place unpromoted pieces. A second friendly unpromoted pawn on the file, a dead-rank drop and pawn-drop mate are illegal.
- Attack uses geometric control, including attacks by pinned pieces. Every action must leave the mover's king safe. A pawn gives check from a neighboring square, so a defending drop cannot interpose. To test pawn-drop mate, the model looks for a board move that makes the king safe before adjudicating repetition or a ply limit.

[Game.lean](Shogi/Game.lean) applies this order after every ply.

1. If the side to move has no locally legal board move or drop, it loses.
2. At the fourth occurrence of the same position, examine the interval from just after its first occurrence through its fourth. A position records the board with ownership and promotions, both hands and the side to move. The initial position counts. If exactly one player checked on all their turns in this interval, that player loses. All other repetitions are neutral.
3. Apply the model's ply limit.
4. At a live turn, a successful entering-king declaration is an additional possible action. Play may continue without a declaration.

An entering king must be safe and in the enemy camp, accompanied there by at least ten of its own non-kings. Only those camp pieces and the declaring side's hand count. Rooks and bishops score five each, other non-kings score one, and promotion leaves the score unchanged.

| Rule | WCSC36 articles 25 and 27 | JSA articles 8–10, no agreement |
| --- | --- | --- |
| Winning declaration | Sente needs 28, Gote 27 | Either side needs 31 |
| Neutral declaration | None | Either side has 24–30 |
| Ordinary repetition | Draw | Swap seats and restart |
| Ply limit | Draw at 320 if play has otherwise survived, including when in check | Replay at 500 unless Gote checks. While extended, replay at the first Gote move that does not check |
| Declarations during extension | No extension | Unavailable from ply 500 onward |

## Why the entire checking interval matters

The following lines reach **exactly the same board, turn and hands at ply 16**. They even share their final eight moves. Play the opening once, then three four-ply blocks.

| Part | USI moves |
| --- | --- |
| Opening | `7g7f 5a5b 8h3c+ 4c4d` |
| Check block | `3c4c 5b5a 4c3c 5a5b` |
| Quiet block | `5i4h 5b6b 4h5i 6b5b` |

Three check blocks lose for Sente. Replacing the first by the quiet block gives a neutral result. Both lines end on **Gote's evasion**, with the next player safe. Testing only the most recent loop would get one of these outcomes wrong. This is the distinction in JSA article 10(10). [Example.lean](Shogi/Example.lean) supplies the two lines and [Tests.lean](Tests.lean) evaluates both rule profiles.

## What Lean verifies

| Result | Statement and proof |
| --- | --- |
| Four-turn defense | [Formations.lean](Shogi/Formations.lean) proves `four_turns_suffice`. For either seat in either rule profile there is a reachable position whose friendly pieces protect the king against all completions and any single enemy move. |
| Capture-free defense | [CaptureFree.lean](Shogi/Formations/CaptureFree.lean) proves `six_turns_suffice`, including empty hands after every ply of the setup. [CaptureFreeSearch.lean](CaptureFreeSearch.lean) checks the mating completions in the computational lower bound. |
| Minimum defenses | [ColumnSearch.lean](ColumnSearch.lean) checks the recapture and occupancy bounds for 26 [middle-rank constructions](ReplyMinimum.md), including a separate pin case. [ProfileAudit.lean](ProfileAudit.lean) checks the blocked layouts and interior mating patterns in the lower bounds. Both are executable calculations supporting the written proof. |
| Two corner replies | [Corner.lean](Shogi/Formations/Corner.lean) proves `two_board_replies` for a king, one promoted knight and four promoted major pieces. [CornerMates.lean](CornerMates.lean) checks the lower-bound attacks on all 28,416 five-piece candidates. |
| Three checking targets | [Checks.lean](Shogi/Formations/Corner/Checks.lean) proves `two_checks_then_any` and `combined_replies`. [CheckingWords.lean](CheckingWords.lean) realizes all 63 possible checking target triples from three initial completions. |
| Three unrestricted replies | [Free.lean](Shogi/Formations/Corner/Free.lean) proves `three_board_replies`. [FourthAttack.lean](FourthAttack.lean) verifies 3,230 source plans in the proof that six defenders cannot guarantee a fourth reply. |
| Exact enumeration | [Enumeration.lean](Shogi/Enumeration.lean) proves `continuation_iff` and `continuations_unique`. Every action accepted by `play?` appears exactly once, with the right successor. |
| Conservation | [Material.lean](Shogi/Material.lean) proves `play_invariants`. Each accepted action switches the turn and preserves the total of board and hand pieces. |
| Finite horizons | [Horizon.lean](Shogi/Horizon.lean) proves `live_below_horizon` and `root_stable`. Adding any extra search depth beyond the given horizon yields exactly the same tree. |
| Strategy interpretation | [Game.lean](Shogi/Game.lean) relates recursive guarantees to minimax. [Replay.lean](Shogi/Replay.lean) proves `Tree.strategy_iff`, giving the equivalent quantification over actual choice functions. |
| Indefinite replays | [Replay.lean](Shogi/Replay.lean) proves `match_win_iff` and `match_safe_iff` for every finite two-player tree with three outcomes. [Shogi.lean](Shogi.lean) specializes the result to the JSA model. |

**Finiteness.** The JSA horizon proof does not rely on 500 as an absolute cutoff. With 40 pieces conserved, each of the fourteen hand counts lies between zero and 40. Even allowing all eight kinds in both promotion states for both colors gives at most 33 states per square, including empty. With the turn bit this yields a cover of size

$$N = 33^{81} \cdot 41^{14} \cdot 2.$$

A live prefix including its present position has at most three occurrences of each position, so it has strictly fewer than $3N$ plies. This generous upper bound certifies termination. The formal proof uses list lengths symbolically and never builds the cover.

**Replays.** At each round a plan may depend on all public choices made in earlier rounds. If one seat can force a win on a single board, the player occupying it can win the first board. If the single-board value is neutral, each player can choose a non-losing plan for their current seat after every swap. Such a plan prevents an opposing win in any finite round. Hence an infinite succession of replays, scored as neutral, leaves both players safe.

## Reproduction

The sole Lean dependency is [Lean 4.36.0 and its bundled Lake](https://github.com/leanprover/lean4/releases/tag/v4.36.0), pinned in [lean-toolchain](lean-toolchain). [lake-manifest.json](lake-manifest.json) has no external packages. With a matching installation on PATH, run from this directory.

```sh
lake build
lake env lean Tests.lean
lake env lean --run CaptureFreeSearch.lean
lake env lean --run ColumnSearch.lean
lake env lean --run ProfileAudit.lean
lake env lean --run CornerMates.lean
lake env lean --run CheckingWords.lean
lake env lean --run FourthAttack.lean
```

On Windows, [Verify.ps1](Verify.ps1) supports Windows PowerShell 5.1 or PowerShell 7. It installs the pinned toolchain if the [elan toolchain manager](https://github.com/leanprover/elan) is on PATH, checks the active version, builds the proofs and runs the tests.

```powershell
.\Verify.ps1
```

The test suite evaluates the first three layers of legal play from the start. Counts are 30, 900 and 25,470, with 48 checking moves in the third layer, matching [ak11's reference enumeration](https://qiita.com/ak11/items/8bd5f2bb0f5b014143c8). Tests also exercise drops, captures, pins, declaration thresholds, repetition, and the 320- and 500-ply boundaries. These are executable regression checks. The theorem audit prints the axioms of the main proofs.

## Scope and limitations

The policy choices below specify a deterministic mathematical game. They are not official tournament rulings.

- JSA article 8 allows an agreed early replay and, in some circumstances, continued play after an ordinary repetition. Here the first fourth occurrence ends the board. Article 9's negotiated point count, organizer options, title-match variations and discretionary judgments are excluded. For the 500-ply rule the model follows the checking side that made move 500, allowing intervening evasions and counterchecks.
- WCSC36 explicitly covers the player with no move. The same loss convention is used for a JSA position with no move even without check. The pawn-drop test is local, so an evasion can count even if repetition would subsequently defeat the defender. The both-sides-always-check case is assigned neutral as a totality convention.
- Clocks, invalid declarations, technical forfeits, agreements and resignation are outside the board model. WCSC36 article 24, for example, can override mate on time. Replays reset the entire game and swap seats without changing either player's capabilities.
- Lean checks the definitions and proofs. Fidelity of a definition to the Japanese rule text requires human judgment. The full game trees are mathematical objects, too large for direct evaluation.

This research was developed for MagicaScript with OpenAI Codex. The associations and cited authors have not reviewed or endorsed these models.
