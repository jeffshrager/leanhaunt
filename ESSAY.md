# Proof Search as Planning: Aesop Solves a Puzzle from Laird's HAUNT

*Jeff Shrager, written with Claude. December 2026.*

This essay demonstrates how to use a general-purpose theorem prover as a planner: how to take a program's rules, pose "the goal can be reached" as a theorem, and let ordinary proof search find the plan. Our example is one room of HAUNT, John Laird's 1979 production-system adventure game, where the goal is to obtain a gem hidden in a bar of soap. The tools are Lean 4 and its best-first proof-search tactic, Aesop.

The method has five steps:

1. Translate each production into a rule of inference, which says when a step is legal and what situation it leads to.
2. State reachability as an inductive predicate, so that Aesop's backward search from the goal walks forward from the start.
3. Fuse each rule with the reachability step, mechanically, so that every rule names the situation it leads to.
4. Run Aesop with every rule weighted equally and no hint about the solution.
5. Read the plan out of the proof term, and replay it in a separate executable model.

In this example, Aesop found a winning four-step route in 82 seconds. Step 3 was necessary: without it the search failed. Along the way we also found the method's main weakness. Aesop expanded 2,364 goals in a space of only 94 distinct states, because it does not detect states it has already seen. The Logic Theorist did detect them, in 1963.

The experiment connects two lines of work that both descend from Newell, Shaw and Simon: heuristic theorem proving, which runs from the Logic Theorist to Lean, and production systems, which run from their models of cognition to Laird's HAUNT and Soar.

## The ancestor that proved theorems

In 1956, Allen Newell, Cliff Shaw and Herbert Simon built the **Logic Theorist** (LT), widely regarded as the first AI program. It proved theorems from Whitehead and Russell's *Principia Mathematica*. Its central idea was not logic but *heuristic search*: start from the statement to be proved, ask what would suffice to prove it, record the resulting subproblems, and work through them, abandoning those that lead nowhere.

Aesop, a proof-search tactic for the Lean theorem prover published in 2023, does this: start from the goal, find the rules whose conclusions match it, record the resulting subgoals, and work through them best first, backtracking from those that fail.

The two descriptions are nearly interchangeable. Modern interactive theorem proving, and Aesop in particular, is a direct descendant of LT. What has changed matters, though. Lean's small, trusted kernel rechecks every proof, so no amount of search heuristics can produce an unsound result.

Newell, Shaw and Simon soon saw that nothing in LT's method was specific to logic. Their next program, the **General Problem Solver** (GPS, 1957-59), generalized it. Any problem stated as a set of states, a goal and operators that transform states could be attacked by the same search, guided by *means-ends analysis*: find the difference between the current state and the goal, and apply an operator that reduces it. GPS solved the Tower of Hanoi and missionaries and cannibals. HAUNT's bathroom is a GPS problem in exactly this sense. This project takes a GPS-style problem and gives it to an LT-style theorem prover.

I have spent the last while bringing LT back to life. My [Executable Archaeology](https://github.com/jeffshrager/ExecutableArchaeology) projects recover historical programs and run the *original code*, rather than modern reimplementations. The Logic Theorist there is Einar Stefferud's 1963 IPL-V version, transcribed card by card from a RAND memorandum and run on a new IPL-V interpreter. It attempts the same 24 theorems as the 1963 printout and gets the same answer on every one. After reading LT's subproblem traces, an Aesop trace is very familiar.

## The other branch: production systems

Newell and Simon also argued that human cognition could be modelled as a **production system**: a large set of condition-action rules that watch a shared working memory and fire when their conditions match.

John Laird, then a graduate student working with Newell at Carnegie Mellon, used this architecture to write a game. **HAUNT** is a text adventure of about 1,500 rules in OPS4, and [Laird describes it](https://laird.engin.umich.edu/haunt) as the first rule-based system with more than a thousand rules. Laird went on, with Newell and Paul Rosenbloom, to build Soar, a cognitive architecture still in use.

One line of descent thus leads to theorem provers like Lean, and the other to large production systems like HAUNT. This project brings them together.

## A puzzle as a theorem

LT treated proving a theorem as finding a path through a space of possibilities. Here we go the other way: to find a path through a space of possibilities, prove a theorem.

The idea that a plan is a kind of proof has a history nearly as long as automatic theorem proving itself. In 1969 Cordell Green's QA3 program generated robot plans by proving, in the situation calculus, that a goal state exists, and then reading the actions out of the constructive proof. That is essentially what we do here. The best-known use of the idea is Terry Winograd's SHRDLU (1968-70), which carried out commands in its blocks world through Micro-Planner, the subset of Carl Hewitt's PLANNER implemented by Gerald Sussman, Winograd and Eugene Charniak. In PLANNER, a goal such as putting one block on another is achieved by "consequent theorems": procedures that match the goal, set up subgoals, and backtrack automatically when one fails. Each of our HAUNT rules plays the role of a consequent theorem, and Aesop's backward search plays the role of Micro-Planner's goal-directed search. What Lean adds is a kernel that checks every step of the resulting plan, and a proof term from which the plan can be extracted mechanically.

Each HAUNT rule becomes a rule of inference. This is production #73, for picking things up, restricted to the soap:

```lean
| rule_73_get_soap
    (now : situation)
    (h_ready : (ready_in_the_bathroom now) = true)
    (h_the_soap_is_here : now.soap = .in_the_bathroom)
    : one_step now .get_soap { now with soap := .in_hand }
```

If it is the player's turn and the soap is here, then *get soap* is a legal step to a situation in which the player holds it. With every rule written this way, the goal is:

```lean
theorem the_gem_can_be_won
    : the_gem_can_be_won_from the_start
  := by
    aesop
```

(The actual call also raises Aesop's search limits.)

A proof of this theorem is a walkthrough. Each step of the proof is a move in the game, and the kernel will not accept an illegal one. Aesop was given sixteen possible steps, including all the unproductive ones: going west (which leaves the room), flushing while standing (fatal), two ways of sitting on the toilet, and `sit in bathtub`, which, because of a typo in the original program, seats the player in the `BATHRUB`, from which no bath can follow. Every rule had the same weight. Aesop was given no indication of which steps were useful.

## Removing the shortcut

The first finding came from reading the rules, not from Aesop. In the original program, typing `WASH` wins at once: the rules fetch the soap, turn on the water, put the player in the tub and produce the gem. That is good game design and a poor search problem, so we removed the washing shortcuts and kept the separate actions. Without them, the prover has to find the combination of separate actions itself.

## First attempt: searching from nowhere

The first attempt failed. We gave Aesop the rules in their most natural form: the gem can be won from here if some step leads *somewhere*, and the gem can be won from *there*.

That produces two subgoals, and Aesop is free to work on the second first. It did, and tried to prove the goal for an unconstrained metavariable: a situation it had not yet determined. The search spread over situations that no legal step produces.

The fix was to fuse each rule with the reachability step, so that every rule says exactly where it leads. A short metaprogram does this to every rule, useful or not. It changes how the problem is posed, not what the answer is. It is also the kind of effect Newell and Simon emphasized: a change of representation can turn an intractable problem into an easy one.

## Second attempt: a solution

```
[enter_bathtub, turn_on_water, get_soap, the_bath_happens]
```

This route was extracted automatically from the finished proof term, and then replayed through a separate executable model of the bathroom, which ends with the gem in hand. The last step is not a player command. Once the player is in the tub, with the water running and the soap in hand, HAUNT's production #1128 fires ("As long as we're here, we might as well wash"), followed by #1126, which yields the gem.

When Aesop was also allowed to unfold the definition of the starting position, a generic normalization, it found a different solution:

```
[get_soap, turn_on_water, drop_soap_in_water, get_gem]
```

This one has no bath: the soap dissolves in the water and the gem is left on the floor. Both are legitimate solutions to Laird's puzzle.

## Redundant search, and what LT did about it

The search was far from efficient:

| | |
|---|---|
| Distinct reachable situations | **94** |
| Legal four-step command sequences | 2,018 |
| ...of which win | 10 |
| Goals Aesop fully expanded | **2,364** |
| Rule applications | about 42,000 |
| Time | 82 seconds |

There are only 94 distinct situations, but Aesop expanded 2,364 goals. It revisits the same states repeatedly, turning the water on and off and treating *sit on toilet* and *mount toilet* as unrelated branches, because it has no record of what it has already seen.

LT had one. The 1963 version includes a routine, M42, the **newness test**, which compares each new subproblem with those already generated and discards duplicates. In a machine with a few thousand words of memory, LT already avoided this redundancy.

To be fair to Aesop, this is not its intended use. It is designed for the many small, routine steps in mathematical proofs, not for planning in a state space. A plain breadth-first search solves this puzzle almost instantly; we ran one to produce the numbers above. Speed was not the point. The point is the method: a general-purpose proof engine with no knowledge of soap, given a program's rules in the right form, finds the plan itself.

## What the prover was and wasn't told

It is easy to leak the answer into a setup like this, so here is the accounting:

- **Given:** the rules of the room, the starting position, the goal, and generous search limits.
- **Given, as search knowledge:** the fused form of the rules. It is general rather than specific to this puzzle, but it made the difference between failure and success, so it counts.
- **Not given:** any ordering of actions, any intermediate goals, any indication that the soap matters, or any preference among rules.

As a negative control, we removed rule #73, so that nothing can be picked up and the gem is unreachable. Aesop failed, as it should: after three minutes it stopped without a proof.

Caveats: the rules were translated by hand rather than executed by an OPS4 interpreter; the model covers one room and allows one seat at a time; and because the gem's location is visible in the rules, Aesop solves the puzzle the way someone who had read the source code would.

## Where this goes

The full game has about 1,500 rules and dozens of rooms. At this rate of redundant expansion, unmodified Aesop would not scale far beyond a single room. What it would need is what LT and GPS already had: a memory of the states it has visited, and a measure of which subproblems are worth pursuing, which is what GPS's differences supplied. For this kind of problem, the next improvement to modern proof search may be an idea from 1959.

---

# Appendix: details

## A. One rule, three ways

Production #1130, as it appears in the recovered HAUNT 4.6 listing (© John E. Laird):

```lisp
((HOLDS SOAP) & =B
 (PLACE BATHROOM)
 WATER-ON
 (INPUT DROP SOAP IN WATER) & =A
 -->
 (<DELETE> =A)
 (<WRITE> |The soap dissolves in the water!!|)
 (IN GEM BATHROOM)
 (<DELETE> =A)
 (<DELETE> =B))
```

Above the arrow is what must be in memory. Below it is what to do: forget the command, forget the soap, remember a gem. (The original deletes the command twice; the second deletion is harmless.)

In Lean, as a legal step:

```lean
| rule_1130_drop_soap_in_water
    (now : situation)
    (h_ready : (ready_in_the_bathroom now) = true)
    (h_we_hold_the_soap : now.soap = .in_hand)
    (h_the_water_is_on : now.water_is_on = true)
    : one_step now .drop_soap_in_water
        { now with soap := .gone, gem := .in_the_bathroom }
```

And as what Aesop gets, after the mechanical fusing, in effect:

```lean
win_by_rule_1130_drop_soap_in_water :
  (ready_in_the_bathroom now) = true →
  now.soap = .in_hand →
  now.water_is_on = true →
  the_gem_can_be_won_from { now with soap := .gone, gem := .in_the_bathroom } →
  the_gem_can_be_won_from now
```

Aesop reads it backwards, from the conclusion: *to win from the current situation, it suffices to hold the soap with the water on, and to be able to win from the situation in which the soap is gone and the gem is on the floor.* This is LT's detachment method: match the goal against the right side of an implication, and the left side becomes the new subproblem.

## B. Walking through the winning proof

| Where we are | Rule | What it needs | Aesop's new goal |
|---|---|---|---|
| Standing, water off, soap on the floor | #1113 enter bathtub | our turn | win from the tub |
| In the tub | #1115 turn on water | our turn | win from the tub, water on |
| In the tub, water on | #73 get soap | soap is here | win holding soap, in the tub, water on |
| All three ready | #1128, #1126 the bath happens | a bath is due | win with the gem in hand |
| Gem in hand | `already_won` | gem in hand | nothing left to do |

The proof itself, with the situations trimmed out:

```lean
win_by_rule_1113_enter_bathtub …
  (win_by_rule_1115_turn_on_water …
    (win_by_rule_73_get_soap …
      (win_by_rules_1128_and_1126_the_bath_happens …
        (the_gem_can_be_won_from.already_won …))))
```

Five nested rule names: the walkthrough, written as a proof term.

## C. A rule you can't skip

In HAUNT, the moment you're in the tub with soap and water, the bath happens. You don't get to type `TURN OFF WATER` first. If Aesop could ignore that, it would be solving a different puzzle. So every player command needs this to be your turn:

```lean
def ready_in_the_bathroom (now : situation) : Bool :=
  (now.place == .bathroom) && !(a_bath_is_due now)
```

and we check that cutting in line fails:

```lean
example : (do_command
      { the_start with
          soap := .in_hand, water_is_on := true, seat := .bathtub }
      .turn_off_water)
    = none := by decide
```

## D. All ten ways to win in four steps

From the exhaustive search, which Aesop never saw. There are none shorter.

```
get soap       turn on water  drop soap in bathtub  get gem
get soap       turn on water  drop soap in water    get gem        ← Aesop, with unfolding
get soap       turn on water  enter bathtub         (bath happens)
get soap       enter bathtub  turn on water         (bath happens)
turn on water  get soap       drop soap in bathtub  get gem
turn on water  get soap       drop soap in water    get gem
turn on water  get soap       enter bathtub         (bath happens)
turn on water  enter bathtub  get soap              (bath happens)
enter bathtub  get soap       turn on water         (bath happens)
enter bathtub  turn on water  get soap              (bath happens) ← Aesop
```

## E. Every attempt, including the flops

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

## F. Try it

```
git clone https://github.com/jeffshrager/leanhaunt
cd leanhaunt
lake build
```

The last file takes about a minute and a half, because the search really runs. The [README](README.md) has the rule-by-rule table and the full list of simplifications.

## Further reading

- A. Newell, J. C. Shaw and H. A. Simon built the Logic Theorist in 1955-56. The version that runs today is E. Stefferud, *The Logic Theory Machine: A Model Heuristic Program*, RAND RM-3731, 1963.
- A. Newell, J. C. Shaw and H. A. Simon, "Report on a general problem-solving program," *Proceedings of the International Conference on Information Processing*, UNESCO, Paris, 1959 (GPS).
- C. Green, "Application of theorem proving to problem solving," *Proceedings of IJCAI-69*, 1969.
- C. Hewitt, "PLANNER: A language for proving theorems in robots," *Proceedings of IJCAI-69*, 1969.
- T. Winograd, *Understanding Natural Language*, Academic Press, 1972 (SHRDLU).
- J. Shrager, [*Executable Archaeology: Reanimating the Logic Theorist*](https://arxiv.org/abs/2611.19167).
- J. Laird, [HAUNT](https://laird.engin.umich.edu/haunt). The [original source](https://github.com/PDP-10/its/tree/master/src/haunt) is in the PDP-10/its repository.
- J. Limperg and A. H. From, [*Aesop: White-Box Best-First Proof Search for Lean*](https://doi.org/10.1145/3573105.3575671), CPP 2023.
