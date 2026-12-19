import leanhaunt.bathroom

set_option autoImplicit false

/-!
# Handing the bathroom to Aesop, mechanically

Given `by_a_step` as it stands, Aesop has to prove two things at once: that some
step leads to `?next`, and that the gem can be won from `?next`. It may take up
the second before it knows what `?next` is, and then it gets lost among
situations that nobody is in.

`make_one_rule_per_step` goes through every constructor of `one_step`, with no
exceptions and in no significant order, and combines each with `by_a_step`. The
result is one rule per legal step, of the form

  if the step's conditions hold now,
  and the gem can be won from the situation the step leads to,
  then the gem can be won from now.

Every rule gets the same weight. Nothing here knows which steps are good ones.
-/

namespace leanhaunt.bathroom

open Lean Meta Elab Command

/-- Combine one constructor of `one_step` with `by_a_step`. -/
def combine_with_by_a_step
    (step_name : Name)
    : MetaM Name
  := do
    let step := mkConst step_name
    let (statement, proof) ← forallTelescope (← inferType step)
      fun conditions conclusion => do
        let #[now, what_we_do, next] := conclusion.getAppArgs
          | throwError "{step_name} is not a step"
        let winnable (there : Expr) := mkApp (mkConst ``the_gem_can_be_won_from) there
        withLocalDeclD `h_the_rest_can_be_done (winnable next) fun the_rest => do
          let proof := mkAppN (mkConst ``the_gem_can_be_won_from.by_a_step)
            #[now, next, what_we_do, mkAppN step conditions, the_rest]
          let givens := conditions.push the_rest
          return (← mkForallFVars givens (winnable now),
                  ← mkLambdaFVars givens proof)
    let rule_name := (`leanhaunt.bathroom).append
      (Name.mkSimple ("win_by_" ++ step_name.getString!))
    addDecl (Declaration.thmDecl
      { name := rule_name, levelParams := [], type := statement, value := proof })
    return rule_name

/-- Make a rule from every constructor of `one_step`, and give them all to Aesop
    with the same weight. -/
elab "make_one_rule_per_step" : command => do
  let info ← getConstInfoInduct ``one_step
  for step_name in info.ctors do
    let rule_name ← liftTermElabM (combine_with_by_a_step step_name)
    let rule := mkIdent rule_name
    elabCommand (← `(attribute [aesop unsafe 50% apply] $rule))

make_one_rule_per_step

attribute [aesop unsafe 50% apply] the_gem_can_be_won_from.already_won

end leanhaunt.bathroom
