import leanhaunt.one_rule_per_step

set_option autoImplicit false

/-!
The same rules given to `solve_by_elim`, which searches depth first: it follows
its first idea as far as the depth limit before it tries a second.
-/

namespace leanhaunt.bathroom

open Lean Elab Tactic

/-- `solve_by_elim` with every generated rule, in the order of the constructors. -/
elab "depth_first " depth:num : tactic => do
  let info ← getConstInfoInduct ``one_step
  let rules := info.ctors.map fun step_name =>
    mkIdent ((`leanhaunt.bathroom).append
      (Name.mkSimple ("win_by_" ++ step_name.getString!)))
  let rules := rules.toArray
  evalTactic (← `(tactic|
    solve_by_elim (maxDepth := $depth) (transparency := .default) only
      [rfl, the_gem_can_be_won_from.already_won, $[$rules:ident],*]))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

example : the_gem_can_be_won_from the_start := by depth_first 6
example : the_gem_can_be_won_from the_start := by depth_first 10
example : the_gem_can_be_won_from the_start := by depth_first 14

end leanhaunt.bathroom
