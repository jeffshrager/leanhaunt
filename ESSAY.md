# A Descendant of the Logic Theorist Takes a Bath

*Jeff Shrager, written with Claude. December 2026.*

There is a gem hidden in a bar of soap, in the bathroom of a haunted mansion, in a computer game from around 1979. We asked a theorem prover to find it.

We didn't ask it to check a walkthrough. We gave it the rules of the bathroom and one sentence to prove: *from here, the gem can be won*. The only way to prove that is to find a way to win. Eighty-two seconds later it had climbed into the tub, turned on the water, picked up the soap, and handed us a mathematically certified bath.

This is the story of why that's fun, and why it closes a loop that began in 1956.

## An ancestor that proved theorems

In 1956, Allen Newell, Cliff Shaw and Herbert Simon built the **Logic Theorist**, which is widely regarded as the first AI program. It proved theorems from Whitehead and Russell's *Principia Mathematica*, and its big idea wasn't logic. It was *search*. Start from the thing you want to prove. Ask what would be enough to prove it. Now you have smaller problems. Keep a list of them, try one, and if it goes nowhere, try another.

Here is **Aesop**, a proof-search tactic for the Lean theorem prover, published in 2023: start from the thing you want to prove. Ask which rules would be enough to prove it. Now you have smaller goals. Keep a queue of them, try the most promising one, and if it goes nowhere, try another.

Sixty-seven years apart, and you could swap the paragraphs. LT is a direct ancestor of the way Lean does proof search, and of Aesop in particular. (What's new is far from trivial. Lean's small, suspicious kernel rechecks every proof, so however wild the search gets, it can't talk you into nonsense.)

Newell, Shaw and Simon soon saw that nothing in this was specific to logic. Their next program, the **General Problem Solver** (GPS, 1957-59), generalized LT. Describe any problem as a state, a goal and some operators that change states, and the same kind of search will work on it, steered by *means-ends analysis*: what's the difference between where I am and where I want to be, and which operator reduces it? GPS did the Tower of Hanoi and missionaries and cannibals. A haunted bathroom is exactly a GPS problem: states, a goal, operators. In effect, this project hands a GPS-style problem back to an LT-style theorem prover.

I have a soft spot for LT, because I've been bringing it back to life. My [Executable Archaeology](https://github.com/jeffshrager/ExecutableArchaeology) projects take historical programs and get the *original code* running again, not a modern rewrite. The Logic Theorist in there is Einar Stefferud's 1963 version, in IPL-V, transcribed card by card from a RAND memorandum and run on a new IPL-V interpreter. It attempts the same 24 theorems as the 1963 printout and gets the same answer on every one. When you've watched LT grind through its subproblem list, an Aesop trace looks very familiar.

## Meanwhile, down the hall, a haunted house

Newell and Simon went on to argue that thinking itself looks like a **production system**: a big pile of *if this, then that* rules, all watching a shared memory and firing when they match.

One of Newell's graduate students at Carnegie Mellon, **John Laird**, did the obvious thing with this profound theory of mind. He wrote a haunted house in it. **HAUNT** is a text adventure made of about 1,500 rules in OPS4, and [Laird describes it](https://laird.engin.umich.edu/haunt) as the first rule-based system to pass a thousand. Laird then went on, with Newell and Paul Rosenbloom, to build Soar, a cognitive architecture that is still going.

So the line splits. One branch leads to theorem provers like Lean. The other leads to production systems, one of which has a toilet that spins you into a secret room. This project puts the two back together.

## The trick: a puzzle is a theorem

LT treated proving a theorem as finding your way through a space of possibilities. We ran that backwards. To find your way through a space of possibilities, prove a theorem.

Take each HAUNT rule and write it as a rule of inference. Here's the one for picking things up, production #73, in Lean:

```lean
| rule_73_get_soap
    (now : situation)
    (h_ready : (ready_in_the_bathroom now) = true)
    (h_the_soap_is_here : now.soap = .in_the_bathroom)
    : one_step now .get_soap { now with soap := .in_hand }
```

If it's your turn, and the soap is here, then *get soap* is a legal step to a world where you're holding it. Do that for every rule, then state the theorem:

```lean
theorem the_gem_can_be_won
    : the_gem_can_be_won_from the_start
  := by
    aesop
```

(The real one has a few extra settings, which just say "take your time.")

A proof of this theorem *is* a walkthrough. Each step in the proof is a move in the game, and the kernel won't accept an illegal one. We gave Aesop sixteen possible steps, including every silly one: go west and leave, flush while standing (fatal), sit on the toilet (twice, there are two ways), and `sit in bathtub`, which thanks to a real typo in the original program seats you in the `BATHRUB`, where nothing good will ever happen. All of them got exactly the same weight. Nobody told Aesop which ones were smart.

## We had to ban washing

Our first discovery wasn't made by Aesop. If you read the original rules, you find that typing `WASH` wins immediately. The program fetches the soap for you, turns on the water, puts you in the tub, and gives you the gem. HAUNT is very accommodating. It's lovely game design and a terrible search problem, so we took out the wash-type shortcuts and left the pieces. You want a bath? Assemble one.

## First try: lost in an imaginary bathroom

The first attempt failed, instructively. We gave Aesop the rules in the most natural form: "the gem can be won from here if some step leads to *somewhere*, and the gem can be won from *there*."

That's two goals, and Aesop is free to start on the second one. So it did. It set off to win the gem from *somewhere*, with no idea where somewhere was. It was planning an elaborate bath in a bathroom that nobody was standing in.

The fix was to fuse the two halves, so that each step says exactly where you land. A little program does this mechanically to every rule, good and bad alike. It's a change in how the question is put, not a hint about the answer. It's also the kind of thing Newell and Simon cared about a great deal: the same problem, represented differently, can go from hopeless to easy.

## Second try: splash

```
[enter_bathtub, turn_on_water, get_soap, the_bath_happens]
```

We didn't type that. It was read by machine out of the finished proof, then replayed through a separate, executable version of the bathroom, which ended with the gem in hand. The last step isn't a command at all. Once you're in the tub with the water running and soap in your hand, HAUNT says "As long as we're here, we might as well wash," and does it for you.

When we let Aesop do one more harmless bit of tidying (unfolding the definition of the starting position), it found a completely different way to win:

```
[get_soap, turn_on_water, drop_soap_in_water, get_gem]
```

No bath. It just dissolved the soap and fished out the gem. Both are real solutions to Laird's puzzle.

## The ancestor knew something

Now the humbling part. Here is how hard that was:

| | |
|---|---|
| Different situations you can possibly get into | **94** |
| Legal four-step sequences | 2,018 |
| ...that win | 10 |
| Positions Aesop worked all the way through | **2,364** |
| Rules it applied on the way | about 42,000 |
| Time | 82 seconds |

There are only 94 situations, and Aesop worked through 2,364. It was visiting the same places again and again: water on, water off, water on, water off. It explored *sit on toilet* and *mount toilet* as if they were separate adventures. It has no idea it has been here before.

The Logic Theorist did! The 1963 version has a routine called M42, the **newness test**, which checks each new subproblem against all the earlier ones and throws out the repeats. With far less memory than a modern doorbell, LT knew better than to walk into the same room twice.

In fairness, this is a strange job for Aesop. It's built for the many small, obvious steps in real mathematical proofs, not for wandering around haunted houses. An ordinary breadth-first search solves this puzzle in an eyeblink, and we ran one to get the numbers above. But speed wasn't the question. The question was whether a general-purpose proof engine, which has never heard of soap, could discover a plan in a world somebody else programmed. It can.

## What was it told, and what wasn't it?

It's easy to cheat at this without noticing, so here are the books:

- **Told:** the rules of the room, the starting position, the goal, and permission to search for a long time.
- **Told, sort of:** the fused form of the rules. That's search knowledge, general rather than specific to this puzzle, but it made the difference between failure and success, so it counts.
- **Not told:** any order of actions, any intermediate goal, any hint that soap matters, any preference for one rule over another.

As a sanity check, we took away rule #73, so nothing can be picked up and the gem is out of reach. Aesop failed, as it should: after three minutes it stopped with no proof.

And some caveats. The rules were translated by hand, not run on a real OPS4. We made it one room, with one seat at a time. "The soap has a gem in it" is a fact you can read in the rules, so Aesop is solving the puzzle the way somebody would who had read the source code. (We've all done it.)

## Where this goes

The whole house is out there: 1,500 rules, an octopus, Dracula, a bathysphere. At this branching factor, plain Aesop wouldn't get far past the bathroom door. What it would need is what LT and GPS already had: a memory of where it has already been, and a sense of which problems look worth working on, which is what GPS's differences were for. For this kind of problem, then, the next step in modern proof search may be something we already did in 1959.

---

# Appendix: the gory details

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

Above the arrow is what must be in memory. Below it is what to do: forget the command, forget the soap, remember a gem. (It deletes the command twice. Belt and suspenders.)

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

Read the last one upside down, the way Aesop does. *Want to win from now? It would be enough to be holding the soap with the water on, and to be able to win from the world where the soap is gone and there's a gem on the floor.* That's LT's "detachment" method: match what you want against the right side of an implication, and the left side becomes your new problem.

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

Five nested rule names. It's a walkthrough with parentheses.

## C. A rule you can't skip

In HAUNT, the moment you're in the tub with soap and water, the bath happens. You don't get to type `TURN OFF WATER` first. If we let Aesop ignore that, it would be playing a different game. So every player command needs this to be your turn:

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
- J. Shrager, [*Executable Archaeology: Reanimating the Logic Theorist*](https://arxiv.org/abs/2611.19167).
- J. Laird, [HAUNT](https://laird.engin.umich.edu/haunt). The [original source](https://github.com/PDP-10/its/tree/master/src/haunt) is in the PDP-10/its repository.
- J. Limperg and A. H. From, [*Aesop: White-Box Best-First Proof Search for Lean*](https://doi.org/10.1145/3573105.3575671), CPP 2023.
