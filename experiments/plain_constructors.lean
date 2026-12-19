import leanhaunt.bathroom

set_option autoImplicit false

/-!
The first attempt: give Aesop the constructors as they stand, without combining
each step with `by_a_step`. EXPECTED: errors, both with Aesop's usual limits and
with higher ones. The trace shows Aesop working on
`the_gem_can_be_won_from ?next` before it knows what `?next` is.
-/

namespace leanhaunt.bathroom

attribute [aesop unsafe 50% constructors] one_step the_gem_can_be_won_from

example
    : the_gem_can_be_won_from the_start
  := by
    aesop

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
example
    : the_gem_can_be_won_from the_start
  := by
    aesop (config :=
      { maxRuleApplications := 3000
        maxRuleApplicationDepth := 60 })

end leanhaunt.bathroom
