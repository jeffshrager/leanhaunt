import leanhaunt.one_rule_per_step

set_option autoImplicit false

/-!
The search in `leanhaunt/search.lean`, except that Aesop may also unfold
`the_start`. EXPECTED: success, by a different route. It takes about two minutes.
-/

namespace leanhaunt.bathroom

attribute [aesop norm unfold] the_start

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option trace.aesop.stats true in
theorem the_gem_can_be_won_another_way
    : the_gem_can_be_won_from the_start
  := by
    aesop (config :=
      { maxRuleApplications := 100000
        maxRuleApplicationDepth := 0
        maxGoals := 0 })

set_option pp.proofs true in
#print the_gem_can_be_won_another_way

end leanhaunt.bathroom
