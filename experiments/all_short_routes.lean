import leanhaunt.replay

set_option autoImplicit false

/-!
An exhaustive comparison: try every list of commands, shortest first, and print
the ones that win. Aesop never sees this.
-/

namespace leanhaunt.bathroom

def every_command
    : List command
  :=
    [.get_soap, .get_gem, .drop_soap, .drop_soap_in_bathtub,
     .drop_soap_in_water, .turn_on_water, .turn_off_water, .enter_bathtub,
     .sit_in_bathtub, .mount_toilet, .sit_on_toilet, .flush, .go_west,
     .the_bath_happens]

/-- Extend each route by every command that can be carried out. -/
def one_command_longer
    (routes : List (List command × situation))
    : List (List command × situation)
  :=
    routes.flatMap fun (so_far, now) =>
      every_command.filterMap fun what_we_do =>
        (do_command now what_we_do).map fun next =>
          (so_far ++ [what_we_do], next)

#eval show IO Unit from do
  let mut routes : List (List command × situation) := [([], the_start)]
  let mut seen : List situation := [the_start]
  for length in [1, 2, 3, 4] do
    routes := one_command_longer routes
    seen := (seen ++ (routes.map Prod.snd)).eraseDups
    let winners := routes.filter fun (_, now) => now.gem = .in_hand
    IO.println s!"{length} steps: {routes.length} legal routes, {winners.length} win"
    for (route, _) in winners do
      IO.println s!"  {route.map fun c => ((reprStr c).splitOn ".").getLast!}"
  let mut growing := true
  while growing do
    let more := (seen ++ ((one_command_longer (seen.map fun s => ([], s))).map
      Prod.snd)).eraseDups
    growing := more.length > seen.length
    seen := more
  IO.println s!"{seen.length} different situations can be reached in all"

end leanhaunt.bathroom
