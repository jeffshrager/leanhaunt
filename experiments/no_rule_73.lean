import leanhaunt.one_rule_per_step

set_option autoImplicit false

/-!
Negative control. The same search, with both uses of production 73 (getting
things) taken away. Nobody can now pick up the soap, so there is no way to win,
and Aesop ought to fail. EXPECTED: an error.
-/

namespace leanhaunt.bathroom

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option trace.aesop.stats true in
example
    : the_gem_can_be_won_from the_start
  := by
    aesop
      (erase win_by_rule_73_get_soap, win_by_rule_73_get_gem)
      (config :=
        { maxRuleApplications := 100000
          maxRuleApplicationDepth := 0
          maxGoals := 0 })

end leanhaunt.bathroom
