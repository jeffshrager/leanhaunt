# leanhaunt

A demonstration of how to use a theorem prover as a planner. The rules of one room of John Laird's HAUNT, an OPS4 adventure game from around 1979, are translated into Lean 4. Reaching the goal is stated as a theorem, and Aesop, Lean's best-first proof-search tactic, finds the plan by proving it.

**For the story, read [ESSAY.md](ESSAY.md).** The original plan is in [haunt_bathroom_proof_search.md](haunt_bathroom_proof_search.md).

## Result

Aesop proves `the_gem_can_be_won_from the_start` in about 82 seconds. The route, read by machine out of the proof it built:

```
[enter_bathtub, turn_on_water, get_soap, the_bath_happens]
```

A separate executable model replays that route and ends with the gem in hand. The main theorem, `some_commands_win`, uses no `sorry` and depends only on the standard axiom `propext`.

## Running it

You need [elan](https://github.com/leanprover/elan). Lean 4.35.0 and Aesop v4.35.0 are pinned.

```
lake build                                         # about 90 s, after Aesop is built
lake env lean experiments/all_short_routes.lean    # any of the experiments
```

| File | What it is |
|---|---|
| `leanhaunt/maze.lean` | A toy maze, as a smoke test |
| `leanhaunt/bathroom.lean` | The bathroom: situations, commands, legal steps |
| `leanhaunt/one_rule_per_step.lean` | Turns every legal step into an Aesop rule, mechanically |
| `leanhaunt/replay.lean` | An executable model, proved to allow exactly the same steps |
| `leanhaunt/search.lean` | The search, the route read from the proof, and its replay |
| `experiments/` | Failed attempts, controls and comparisons (not part of `lake build`) |
| `haunt_bathroom_rules.txt` | The HAUNT productions concerned |

## What the prover was given

- **Domain knowledge:** the start, the goal, and all sixteen legal steps, including the useless and fatal ones.
- **Search knowledge:** each step is combined with "and the rest can be won from there" into a single rule. This is done by a program, to every step alike. Aesop's general limits are raised. All rules have the same 50% weight.
- **Solution knowledge:** none. No ordering, intermediate situations or helpful lemmas.

## Attempts

| Attempt | Outcome |
|---|---|
| Rules as plain constructors, Aesop's usual limits | Failed |
| Same, higher limits | Failed in a few seconds |
| One fused rule per step, usual limits | Failed |
| Same, up to 5,000 rule applications | Failed in about 10 s |
| **Same, up to 100,000 rule applications** | **Found the bath, 82 s** |
| Same, also unfolding `the_start` | Found the dissolving-soap route, about 2 min (106 s and 114 s in two runs) |
| Negative control: rule #73 removed, so winning is impossible | Failed, correctly: no proof. It stopped at Lean's recursion limit after 3 min 17 s |
| `solve_by_elim` (depth first) at depths 6, 10 and 14 | No answer within the 4-minute limit; stopped |
| Exhaustive search, for comparison | All ten shortest routes, under 2 s |

## From HAUNT to Lean

| Production | In Lean | Notes |
|---|---|---|
| #73 | `rule_73_get_soap`, `rule_73_get_gem` | One general rule, used for the two objects that matter |
| #80 | `rule_80_drop_soap` | Soap only |
| #921 | `the_start` | Initialization, with the player placed in the bathroom |
| #1096 | `rule_1096_go_west` | Leaving ends the attempt; there is no way back |
| #1106, #1107 | `rule_1106_mount_toilet`, `rule_1107_sit_on_toilet` | |
| #1108 | `rule_1108_flush_and_die` | When not on the toilet; #1110 outranks it otherwise |
| #1110, #1145 | `rule_1110_flush_to_the_backroom`, `rule_1145_flush_back_to_the_bathroom` | |
| #1113 | `rule_1113_enter_bathtub` | `mount bathtub` does the same and is omitted |
| #1114 | `rule_1114_sit_in_bathtub` | Keeps the original's typo, `BATHRUB` |
| #1115, #1118 | `rule_1115_turn_on_water`, `rule_1118_turn_off_water` | |
| #1128, #1126 | `rules_1128_and_1126_the_bath_happens` | Automatic, and blocks other commands until it is done |
| #1129, #1130 | `rule_1129_drop_soap_in_bathtub`, `rule_1130_drop_soap_in_water` | Only with the water on |

## Simplifications

All results are about this model, not about the historical program running.

- **The washing shortcuts are left out:** #1121-1125, #1127 and #1132-1134. With them, `wash` alone wins, because the rules fetch the soap, fill the tub and get in by themselves. That makes a poor search problem.
- The rules were translated by hand. There is no OPS4 interpreter, conflict resolution or refraction here. Priority matters in two places, and is written into the conditions: an automatic bath comes before any command, and #1110 comes before #1108.
- Only one seat at a time. In HAUNT, `(SITON TOILET)` and `(SITON BATHTUB)` can both hold.
- A command is a whole, canonical phrase. Synonyms, parsing, time, messages and scoring are omitted, and so are commands that only print something.
- Objects from other rooms, and their rules, are omitted. In the backroom, the only thing modeled is flushing.

## Credits

HAUNT is copyright 1979-1982 by John E. Laird. The excerpts are quoted for comparison with the model; the [original source](https://github.com/PDP-10/its/tree/master/src/haunt) is in the PDP-10/its repository. Lean code and text by Jeff Shrager, with Claude.
