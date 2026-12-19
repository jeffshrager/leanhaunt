import Aesop

set_option autoImplicit false

/-!
# A toy maze, to check that Aesop searches

Every passage in the maze is listed, with the same weight, and Aesop must find
the way out for itself. Room `b` is a dead end; room `e` leads to the exit but
cannot be reached.
-/

namespace leanhaunt.maze

inductive room where
  | a | b | c | d | e | g

@[aesop unsafe 50% constructors]
inductive reachable : room → Prop where
  | start : reachable .a
  | e_to_g : (reachable .e) → (reachable .g)
  | a_to_b : (reachable .a) → (reachable .b)
  | c_to_d : (reachable .c) → (reachable .d)
  | d_to_g : (reachable .d) → (reachable .g)
  | a_to_c : (reachable .a) → (reachable .c)

theorem there_is_a_way_out
    : reachable .g
  := by
    aesop

/-- info: theorem leanhaunt.maze.there_is_a_way_out : reachable room.g :=
reachable.d_to_g (reachable.c_to_d (reachable.a_to_c reachable.start)) -/
#guard_msgs in
#print there_is_a_way_out

end leanhaunt.maze
