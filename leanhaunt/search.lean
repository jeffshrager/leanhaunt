import leanhaunt.one_rule_per_step
import leanhaunt.replay

set_option autoImplicit false

/-!
# Aesop looks for the gem

Aesop is given the start, the goal and one equally weighted rule per legal step.
The options only raise its general limits on how long it may look. It takes
about a minute and a half.
-/

namespace leanhaunt.bathroom

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option trace.aesop.stats true in
theorem the_gem_can_be_won
    : the_gem_can_be_won_from the_start
  := by
    aesop (config :=
      { maxRuleApplications := 100000
        maxRuleApplicationDepth := 0
        maxGoals := 0 })

/-- The same thing, said about lists of commands. -/
theorem some_commands_win
    : ∃ (commands : List command) (final : situation),
        (executes the_start commands final) ∧ (final.gem = .in_hand)
  := winning_means_some_commands_win the_start the_gem_can_be_won

/-! ## Reading the route out of the proof -/

open Lean Meta Elab Command

/-- Collect the commands in a proof, outermost (first) step first. -/
partial def commands_in_the_proof
    (proof : Expr)
    : MetaM (List Expr)
  := do
    let proof := proof.consumeMData
    if proof.isAppOfArity ``the_gem_can_be_won_from.by_a_step 5 then
      let arguments := proof.getAppArgs
      return arguments[2]! :: (← commands_in_the_proof arguments[4]!)
    if proof.isAppOfArity ``the_gem_can_be_won_from.already_won 2 then
      return []
    if proof.isAppOfArity ``id 2 then
      return (← commands_in_the_proof proof.getAppArgs[1]!)
    match proof.getAppFn with
    | .const name levels =>
        let some value := (← getConstInfo name).value? (allowOpaque := true)
          | throwError "can't look inside {name}"
        commands_in_the_proof
          ((value.instantiateLevelParams
              (← getConstInfo name).levelParams levels).beta proof.getAppArgs)
    | _ => throwError "unexpected proof step: {proof}"

/-- Define a list of commands by reading it out of a proof. -/
elab "read_route " route:ident " out_of " theorem_name:ident : command => do
  liftTermElabM do
    let name ← realizeGlobalConstNoOverload theorem_name
    let commands ← commands_in_the_proof (mkConst name)
    let value ← mkListLit (mkConst ``command) commands
    addAndCompile (Declaration.defnDecl
      { name := (← getCurrNamespace) ++ route.getId
        levelParams := []
        type := ← inferType value
        value := value
        hints := .abbrev
        safety := .safe })

read_route the_route_aesop_found out_of the_gem_can_be_won

#eval the_route_aesop_found

/-! ## Replaying it -/

#eval do_commands the_start the_route_aesop_found

/-- Computed, not searched for: the route really ends with the gem in hand. -/
theorem the_route_works
    : ((do_commands the_start the_route_aesop_found).map situation.gem)
        = (some gem_status.in_hand)
  := by
    decide

/-- info: 'leanhaunt.bathroom.some_commands_win' depends on axioms: [propext] -/
#guard_msgs in
#print axioms some_commands_win

end leanhaunt.bathroom
