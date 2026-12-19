import leanhaunt.bathroom

set_option autoImplicit false

/-!
# Doing commands, instead of searching for them

`do_command` is a second account of the bathroom, written as a function that
runs. `doing_agrees_with_the_rules` proves that it allows exactly the steps
`one_step` allows. We use it to replay whatever route Aesop finds.
-/

namespace leanhaunt.bathroom

/-- Carry out one command, or return `none` if it has no effect we model. -/
def do_command
    (now : situation)
    (what_we_do : command)
    : Option situation
  :=
    let ready := ready_in_the_bathroom now
    match what_we_do with
    | .get_soap =>
        if ready ∧ (now.soap = .in_the_bathroom)
        then some { now with soap := .in_hand } else none
    | .get_gem =>
        if ready ∧ (now.gem = .in_the_bathroom)
        then some { now with gem := .in_hand } else none
    | .drop_soap =>
        if ready ∧ (now.soap = .in_hand)
        then some { now with soap := .in_the_bathroom } else none
    | .drop_soap_in_bathtub | .drop_soap_in_water =>
        if ready ∧ (now.soap = .in_hand) ∧ (now.water_is_on = true)
        then some { now with soap := .gone, gem := .in_the_bathroom } else none
    | .turn_on_water =>
        if ready then some { now with water_is_on := true } else none
    | .turn_off_water =>
        if ready ∧ (now.water_is_on = true)
        then some { now with water_is_on := false } else none
    | .enter_bathtub =>
        if ready then some { now with seat := .bathtub } else none
    | .sit_in_bathtub =>
        if ready then some { now with seat := .bathrub } else none
    | .mount_toilet | .sit_on_toilet =>
        if ready then some { now with seat := .toilet } else none
    | .flush =>
        if now.place = .backroom then some { now with place := .bathroom }
        else if ready ∧ (now.seat = .toilet)
        then some { now with place := .backroom }
        else if ready then some { now with place := .dead } else none
    | .go_west =>
        if ready then some { now with place := .bedroom } else none
    | .the_bath_happens =>
        if (now.place = .bathroom) ∧ (a_bath_is_due now)
        then some { now with soap := .gone, gem := .in_hand } else none

/-- Carry out a list of commands, stopping with `none` at the first failure. -/
def do_commands
    : situation → List command → Option situation
  | now, [] => some now
  | now, what_we_do :: the_rest =>
      match do_command now what_we_do with
      | some next => do_commands next the_rest
      | none => none

/-- The function and the rules describe the same bathroom. The proof goes
    through every command and every kind of situation; `simp_all` is only doing
    that bookkeeping. -/
theorem doing_agrees_with_the_rules
    (now next : situation)
    (what_we_do : command)
    : ((do_command now what_we_do) = (some next))
        ↔ (one_step now what_we_do next)
  := by
    constructor
    · intro h_it_was_done
      cases what_we_do <;> simp only [do_command] at h_it_was_done <;>
        (repeat' split at h_it_was_done) <;>
        simp only [Option.some.injEq, reduceCtorEq] at h_it_was_done <;>
        subst h_it_was_done <;> constructor <;> simp_all
    · intro h_the_step_is_legal
      cases h_the_step_is_legal <;>
        simp_all [do_command, ready_in_the_bathroom]

/-- Any route that replays successfully is a legal route. -/
theorem doing_them_all_is_legal
    (commands : List command)
    : ∀ (now final : situation),
        ((do_commands now commands) = (some final))
          → (executes now commands final)
  := by
    induction commands with
    | nil =>
        intro now final h_they_were_done
        cases h_they_were_done
        exact executes.done now
    | cons what_we_do the_rest the_rest_is_legal =>
        intro now final h_they_were_done
        unfold do_commands at h_they_were_done
        split at h_they_were_done
        · rename_i next h_the_first_was_done
          exact executes.more now next final what_we_do the_rest
            ((doing_agrees_with_the_rules now next what_we_do).mp
              h_the_first_was_done)
            (the_rest_is_legal next final h_they_were_done)
        · cases h_they_were_done

/-! ## A few spot checks of single steps (computation, not proof) -/

/-- The soap can be picked up at the start. -/
example : (do_command the_start .get_soap)
    = (some { the_start with soap := .in_hand }) := by decide

/-- There is no gem to pick up at the start. -/
example : (do_command the_start .get_gem) = none := by decide

/-- You can't drop soap you don't hold. -/
example : (do_command the_start .drop_soap) = none := by decide

/-- Soap doesn't dissolve without water. -/
example : (do_command { the_start with soap := .in_hand } .drop_soap_in_water)
    = none := by decide

/-- Flushing while standing is fatal. -/
example : (do_command the_start .flush)
    = (some { the_start with place := .dead }) := by decide

/-- When a bath is due, the player can't turn off the water first. -/
example : (do_command
      { the_start with
          soap := .in_hand, water_is_on := true, seat := .bathtub }
      .turn_off_water)
    = none := by decide

/-- Sitting in the `BATHRUB`, with soap and water, doesn't make a bath due. -/
example : (do_command
      { the_start with
          soap := .in_hand, water_is_on := true, seat := .bathrub }
      .the_bath_happens)
    = none := by decide

end leanhaunt.bathroom
