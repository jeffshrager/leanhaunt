# HAUNT as a theorem-proving problem: a bathroom-only Lean 4 demo

## Motivation

We want to explore whether a modern theorem prover can **discover a path through a complex space of program executions**, rather than merely verify a path supplied by a programmer. The proof of a reachability theorem should, in an appropriate representation, encode a sequence of legal actions leading to a desired state.

There is a nice historical aspect to this: the Logic Theorist (Newell, Shaw and Simon, 1956) treated mathematical proof as a problem of heuristic search. Here we want to turn that idea around and use modern heuristic proof search to solve a nonmathematical problem. HAUNT, John Laird's large OPS4 production-system adventure from the early 1980s, happens to offer an interesting source of such problems.

This is an exploratory research experiment in automated proof search, not a project to make a playable version of HAUNT or recreate its content. The objective is not to build a cognitive architecture, nor to demonstrate that a precomputed walkthrough is correct.

## Scope: ONLY the bathroom demo

The input is the recovered production-memory listing `haunt_ops4_rules.txt`, labeled HAUNT 4.6 (21 June 1982). It contains 1,520 productions. **Do not translate the complete program, build the house, or implement the complete OPS4 interpreter for this experiment.** Use the supplied source to analyze the small bathroom subsystem and formalize its relevant transition behavior.

The local target is to establish reachability of a state in which the agent possesses the gem, starting from a specified bathroom state in which the gem has not yet been acquired. The exact projected initial state must be made explicit and justified from the listing, especially production #921 (initialization). We may assume the agent is already in the bathroom. We are not trying to prove that it can reach the bathroom from the global starting state.

The bathroom is small but interesting because it includes inventory changes, conditional effects, negative conditions, competing rules, and intermediate productions triggered by other productions. Do not assume that every production firing corresponds to a player action.

Relevant source regions to examine:

- #73: general object acquisition, along with competing general input/acquisition rules.
- #341: scoring for acquisition of the gem, including an absence test.
- #921: initial working memory.
- #1106–1140: bathroom-local behavior, including washing and related conditions.
- Relevant input-normalization, turn-management and fallback rules, as necessary to define the boundary of a command.
- Other productions only if a dependency analysis shows they are necessary for the local demo.

These are starting points, not a complete or preselected solution. The agent should determine and document the appropriate closure of rules, including unsuccessful alternatives and competing rules. Production numbers should be retained as provenance for the formal model. The underwater subsystem and all other rooms are out of scope. Treat scoring as an optional extension; the first goal is possession of the gem.

## The central distinction: finding a proof vs. checking one

Lean's kernel checks proofs. Tactics, on the other hand, can construct proofs by searching for ways to satisfy the current goal and its subgoals.

We are particularly interested in Aesop, an extensible best-first proof search tactic for Lean 4. Its rule set can be customized, and it explores alternative applications of rules that may generate new goals. The simpler `solve_by_elim` tactic also offers backtracking proof search.

The following *synthetic* toy maze illustrates the principle. The constructors of the predicate encode all the available connections; they do not encode a particular solution.

```lean
import Aesop

inductive Room where
  | a | b | c | d | e | g

@[aesop unsafe 50% constructors]
inductive Reachable : Room → Prop where
  | start : Reachable .a
  | eg : Reachable .e → Reachable .g
  | ab : Reachable .a → Reachable .b
  | cd : Reachable .c → Reachable .d
  | dg : Reachable .d → Reachable .g
  | ac : Reachable .a → Reachable .c

theorem escape : Reachable .g := by
  aesop
```

Aesop should discover a proof equivalent to:

```lean
Reachable.dg
  (Reachable.cd
    (Reachable.ac Reachable.start))
```

This is the path A → C → D → G. B is a dead end reachable from the start; E is an unreachable predecessor of the goal. Every constructor is available to the search, with the same heuristic weight.

The 50% annotation is a search-priority parameter, not a probability of logical truth. Unsafe is Aesop terminology for rules whose application can entail backtracking, not unsound inference.

The example is illustrative and has not yet been compiled in this project; verify it with the selected Lean/Aesop version as a smoke test. See also the tactic documentation for `aesop?` (suggest a proof script), `trace.aesop`, and `trace.aesop.proof`.

## Formalization strategy

Prefer separating a formal representation of the state-transition semantics from the solver.

The production listing is already fairly declarative, so in the long run a generic representation of OPS4 patterns, variable bindings and effects could be attractive. For the demo, however, do not spend weeks implementing a general interpreter. Use a small, auditable formal abstraction of the selected rules, and keep the semantics and search sufficiently separate that the example can be expanded later.

Consider two levels of transition:

1. **Internal production transition:** a rule is enabled in a given working-memory state, is selected by the applicable scheduling/conflict-resolution policy, and produces another working-memory state. It may assert or delete facts, update values, or produce intermediate input/status facts.
2. **External command transition:** a legal player command is introduced at an input boundary, followed by the internal transitions required to reach the next input boundary (or another specified terminal condition).

The prover should search over allowable player actions, not have arbitrary freedom to choose or inject internal facts or fire a lower-priority production when a higher-priority one must execute.

This matters because OPS4 uses destructive updates and negated tests. Representing every production as an unconditional Horn implication between timeless facts would permit invalid plans: the prover might use a resource after it has already been consumed, or establish a negated condition from a different point in time.

Use a state-indexed relation, for example the following schematic definitions (not prescribed implementation code):

```lean
-- An internal production firing.
Fires : State → RuleId → State → Prop

-- One legal command, including the intervening rule firings.
Turn : State → Command → State → Prop

-- The inductive closure of command transitions, with a trace.
inductive Executes : State → List Command → State → Prop where
  | done (s : State) : Executes s [] s
  | more : Turn s cmd t →
           Executes t cmds u →
           Executes s (cmd :: cmds) u
```

The main goal could then take the form:

```lean
theorem bathroom_reachable :
    ∃ (cmds : List Command) (s : State),
      Executes bathroomInitial cmds s ∧ HoldsGem s := by
  aesop
```

This theorem shape is illustrative: a different representation may be easier for automated search. For example, an inductive reachability predicate generated from legal transition rules may expose their premises more directly to Aesop than a deeply opaque executable interpreter. Do not pick a formulation that silently precomputes the solution.

The key requirement is that the final proof justify an actual legal trace from the specified initial state, including relevant state updates.

For the first experiment it is reasonable to model finite canonical commands rather than arbitrary natural-language strings, omit narrative output, and project irrelevant state variables away. Explicitly list these simplifications. Don't claim exact equivalence to the historical engine without establishing it: the file is a decompilation of the original Rete network, includes untargeted recovered variables, and contains conflict-resolution rank metadata but does not by itself settle every question about the interpreter's scheduling, element identity or refraction. If necessary, specify an explicit local scheduling policy and state that all formal results are relative to that policy.

When projecting state, check whether discarded facts can affect the retained transitions or their selection. Retain or conservatively model such dependencies. Never use arbitrary production order as though it were verified OPS4 semantics.

## Experimental protocol

### Stage 0: calibrate

- Set up a minimal Lean 4 project with Aesop, pin the toolchain and dependencies, and compile the synthetic graph example.
- Try `aesop?`, inspect the constructed proof, and enable trace output. This demonstrates proof search independent of the bathroom puzzle.

### Stage 1: model the local subsystem

- Read the relevant source rules, identify dependencies and record rule numbers.
- Define the local initial state, legal command space, transition rules and target.
- Include plausible but nonproductive alternatives and competing rules; do not prune the rule set down to a known winning sequence.
- Test individual transitions and some nontransitions. Verify that internal effects, deletion, absence tests, and rule selection are handled consistently with the stated semantics.
- Make clear which facts and operations are modeled and which are abstracted away.

### Stage 2: unmodified proof automation

- Register the formal rules with Aesop mechanically or uniformly, initially with no goal-specific rule priorities.
- Attempt the main reachability theorem using ordinary Aesop. Optionally compare `solve_by_elim`.
- Supply only the domain rules, initial state, target and generic proof-building rules such as reachability constructors. Do not supply intermediate states, known successful commands, goal-specific action ordering, or a lemma that already encapsulates the solution.
- Record tactic configuration, resource/depth limits, elapsed time, success or failure, and available search statistics. A timeout is an experimental result, not a proof of unreachability.

### Stage 3: inspect the outcome

If search succeeds, recover the actual command sequence from the constructed proof (and, where practical, the sequence of internal rule firings). Print the human-readable trace, then independently replay it against the formal transition semantics. The kernel-checked proof must not rely on `sorry`, solution axioms, or unverified claims about transition legality.

If a theorem merely says that a witness exists, make sure the witness can actually be inspected. Lean erases propositions during ordinary program execution; an existential proof is not necessarily an executable solver returning a list. Options include inspecting the proof term or having proof search produce explicit trace data accompanied by a correctness proof.

If ordinary automation fails, analyze the search trace before changing anything. Try generic improvements separately, in order of increasing intervention: improved indexing/normalization, loop detection, bounded search with increasing depth, relevance-based premise selection, or other domain-independent heuristics. Report whether these changes improve performance. Do not insert the winning path as additional knowledge.

A conventional BFS or graph-based planner can be used as a comparison and positive-control oracle for the projected finite model. Do not feed its discovered path into the Aesop baseline. A proof generated by replaying a BFS result is useful, but answers a different experimental question: verification of a computed path rather than discovery via general-purpose proof search.

## Deliverables

1. Compiling Lean source for the synthetic graph and bathroom-local formal model, with versioned dependencies and runnable instructions.
2. A source-to-model mapping for the retained OPS4 rules and a list of assumptions/abstractions, including treatment of rule priority, refraction and command boundaries.
3. The attempted reachability theorem and the exact automated tactic invocation, whether successful or not.
4. Search traces or summary measurements, and if successful a readable proof-derived command trace with an independent replay check.
5. A short discussion of what had to be supplied to the prover and whether it constitutes general domain knowledge, search knowledge or solution-specific knowledge.

Optional follow-up (only after baseline): prove a bounded optimality result, demonstrate two distinct solution traces, or characterize unreachable local states. Do not attempt the whole game at this stage.

## What counts as success?

The primary measure is not the complexity of the port. It is learning whether and how an ordinary proof engine can derive a solution to a nontrivial program-defined reachability problem *without being told the path*.

A successful small demo would be compelling. A carefully documented failure, showing where general-purpose theorem proving breaks down and what kind of additional search knowledge is needed, would also be scientifically interesting.

## References

- Jannis Limperg and Asta Halkjær From (2023). *Aesop: White-Box Best-First Proof Search for Lean.* CPP 2023. https://doi.org/10.1145/3573105.3575671
- Aesop documentation and examples: https://github.com/leanprover-community/aesop
- Lean/mathlib tactic reference, including `solve_by_elim`: https://leanprover-community.github.io/mathlib4_docs/tactics.html
- Historical context and the supplied HAUNT OPS4 source listing: `haunt_ops4_rules.txt`. A modern reanimation's project notes are at https://github.com/jscalo/haunt/; the experimental formal model should be based on the supplied recovered rules, not on a walkthrough or the web implementation.
