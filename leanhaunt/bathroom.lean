import Aesop

set_option autoImplicit false

/-!
# HAUNT's master bathroom, as a set of legal steps

This file says what the bathroom is like and what one can do there. It says
nothing about how to win. Each constructor of `one_step` is a hand translation
of a HAUNT 4.6 production, whose number is in its name; the productions
themselves are in `haunt_bathroom_rules.txt`. The README lists what was
simplified or left out.
-/

namespace leanhaunt.bathroom

inductive location where
  | bathroom | bedroom | backroom | dead
  deriving DecidableEq, Repr

inductive soap_status where
  | in_the_bathroom | in_hand | gone
  deriving DecidableEq, Repr

inductive gem_status where
  | hidden | in_the_bathroom | in_hand
  deriving DecidableEq, Repr

/-- `bathrub` is not our typing error but HAUNT's, in production 1114. -/
inductive seat_status where
  | nowhere | bathtub | bathrub | toilet
  deriving DecidableEq, Repr

structure situation where
  place : location
  soap : soap_status
  gem : gem_status
  water_is_on : Bool
  seat : seat_status
  deriving DecidableEq, Repr

/-- What the player can type, and `the_bath_happens`, which nobody types:
    HAUNT does it unasked as soon as everything is ready. -/
inductive command where
  | get_soap | get_gem | drop_soap
  | drop_soap_in_bathtub | drop_soap_in_water
  | turn_on_water | turn_off_water
  | enter_bathtub | sit_in_bathtub
  | mount_toilet | sit_on_toilet
  | flush | go_west
  | the_bath_happens
  deriving DecidableEq, Repr

/-- Production 921 (initialization), seen from the bathroom. -/
def the_start
    : situation
  :=
    { place := .bathroom
      soap := .in_the_bathroom
      gem := .hidden
      water_is_on := false
      seat := .nowhere }

/-- Soap in hand, seated in the tub, water on: production 1128 is about to fire,
    and the player cannot get a command in first. -/
def a_bath_is_due
    (now : situation)
    : Bool
  :=
    (now.soap == .in_hand) && (now.seat == .bathtub) && now.water_is_on

/-- The player is in the bathroom and it is their turn. -/
def ready_in_the_bathroom
    (now : situation)
    : Bool
  :=
    (now.place == .bathroom) && !(a_bath_is_due now)

/-- One legal step, from one situation to the next. -/
inductive one_step : situation → command → situation → Prop where
  | rule_73_get_soap
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      (h_the_soap_is_here : now.soap = .in_the_bathroom)
      : one_step now .get_soap { now with soap := .in_hand }
  | rule_73_get_gem
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      (h_the_gem_is_here : now.gem = .in_the_bathroom)
      : one_step now .get_gem { now with gem := .in_hand }
  | rule_80_drop_soap
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      (h_we_hold_the_soap : now.soap = .in_hand)
      : one_step now .drop_soap { now with soap := .in_the_bathroom }
  | rule_1096_go_west
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      : one_step now .go_west { now with place := .bedroom }
  | rule_1106_mount_toilet
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      : one_step now .mount_toilet { now with seat := .toilet }
  | rule_1107_sit_on_toilet
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      : one_step now .sit_on_toilet { now with seat := .toilet }
  | rule_1108_flush_and_die
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      (h_not_on_the_toilet : now.seat ≠ .toilet)
      : one_step now .flush { now with place := .dead }
  | rule_1110_flush_to_the_backroom
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      (h_on_the_toilet : now.seat = .toilet)
      : one_step now .flush { now with place := .backroom }
  | rule_1113_enter_bathtub
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      : one_step now .enter_bathtub { now with seat := .bathtub }
  | rule_1114_sit_in_bathtub
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      : one_step now .sit_in_bathtub { now with seat := .bathrub }
  | rule_1115_turn_on_water
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      : one_step now .turn_on_water { now with water_is_on := true }
  | rule_1118_turn_off_water
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      (h_the_water_is_on : now.water_is_on = true)
      : one_step now .turn_off_water { now with water_is_on := false }
  | rules_1128_and_1126_the_bath_happens
      (now : situation)
      (h_in_the_bathroom : now.place = .bathroom)
      (h_a_bath_is_due : (a_bath_is_due now) = true)
      : one_step now .the_bath_happens
          { now with soap := .gone, gem := .in_hand }
  | rule_1129_drop_soap_in_bathtub
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      (h_we_hold_the_soap : now.soap = .in_hand)
      (h_the_water_is_on : now.water_is_on = true)
      : one_step now .drop_soap_in_bathtub
          { now with soap := .gone, gem := .in_the_bathroom }
  | rule_1130_drop_soap_in_water
      (now : situation)
      (h_ready : (ready_in_the_bathroom now) = true)
      (h_we_hold_the_soap : now.soap = .in_hand)
      (h_the_water_is_on : now.water_is_on = true)
      : one_step now .drop_soap_in_water
          { now with soap := .gone, gem := .in_the_bathroom }
  | rule_1145_flush_back_to_the_bathroom
      (now : situation)
      (h_in_the_backroom : now.place = .backroom)
      : one_step now .flush { now with place := .bathroom }

/-- The goal, stated so that searching backward from it walks forward
    through the bathroom. -/
inductive the_gem_can_be_won_from : situation → Prop where
  | already_won
      (now : situation)
      (h_we_hold_the_gem : now.gem = .in_hand)
      : the_gem_can_be_won_from now
  | by_a_step
      (now next : situation)
      (what_we_do : command)
      (h_the_step_is_legal : one_step now what_we_do next)
      (h_the_rest_can_be_done : the_gem_can_be_won_from next)
      : the_gem_can_be_won_from now

/-- Carrying out a list of commands, one legal step after another. -/
inductive executes : situation → List command → situation → Prop where
  | done
      (now : situation)
      : executes now [] now
  | more
      (now next final : situation)
      (what_we_do : command)
      (the_rest : List command)
      (h_the_step_is_legal : one_step now what_we_do next)
      (h_the_rest_is_legal : executes next the_rest final)
      : executes now (what_we_do :: the_rest) final

/-- If the gem can be won, then some list of legal commands wins it. This holds
    for every situation, and so says nothing about which list. -/
theorem winning_means_some_commands_win
    (now : situation)
    (h_winnable : the_gem_can_be_won_from now)
    : ∃ (commands : List command) (final : situation),
        (executes now commands final) ∧ (final.gem = .in_hand)
  := by
    induction h_winnable with
    | already_won now h_we_hold_the_gem =>
        exact ⟨[], now, executes.done now, h_we_hold_the_gem⟩
    | by_a_step now next what_we_do h_the_step_is_legal _ the_rest_wins =>
        obtain ⟨the_rest, final, the_rest_is_legal, we_hold_the_gem⟩ :=
          the_rest_wins
        exact ⟨what_we_do :: the_rest, final,
          executes.more now next final what_we_do the_rest
            h_the_step_is_legal the_rest_is_legal,
          we_hold_the_gem⟩

end leanhaunt.bathroom
