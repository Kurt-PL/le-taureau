(* Print Assumptions of the main theorems.  Each must print "Closed under the global context". *)
From LeTaureau Require Import Walls GuardOrder Certain Textual CheckerSound Examples ExamplesLoop ExamplesStoreBack ExamplesText ExamplesCertain ExamplesValue ExamplesNothing ExamplesAlike.
(* the theorems for the executions of the text *)
Print Assumptions values_text.
Print Assumptions race_free_sc_text.
Print Assumptions fenced_sc_text.
Print Assumptions write_back_text.
Print Assumptions interleaving_text.
Print Assumptions calm_text.
(* their executions on walks, and an assumption made again *)
Print Assumptions text_walked.
Print Assumptions again_holds.
Print Assumptions again_failing.
Print Assumptions again_certain.
(* the checker *)
Print Assumptions text_checks_sound.
Print Assumptions text_checks_complete.
Print Assumptions text_refused.
(* examples *)
Print Assumptions pg_applies.
Print Assumptions tg_early.
Print Assumptions tm_early.
Print Assumptions pm_unbounded.
Print Assumptions Fence.applies.
Print Assumptions Loop.s0_is_early.
Print Assumptions ps_racy.
Print Assumptions pm_applies.
Print Assumptions pl_racy.
Print Assumptions stale_not_admissible.
Print Assumptions fresh_admissible.
Print Assumptions Differ.refused_by_certainty.
Print Assumptions Differ.admitted_wide.
Print Assumptions loop_admitted.
Print Assumptions Waiting.refused.
Print Assumptions Branches.both_admitted.
Print Assumptions Branches.one_refused.
Print Assumptions Joint.admitted.
Print Assumptions Joint.not_certain_without.
(* each test on an early part *)
Print Assumptions closing_refused.
Print Assumptions closing_admitted.
Print Assumptions counted_refused.
Print Assumptions operands_refused.
Print Assumptions operands_admitted.
Print Assumptions assumption_refused.
Print Assumptions assumption_admitted.
Print Assumptions uniform_refused.
Print Assumptions uniform_admitted.
Print Assumptions symbols_refused.
Print Assumptions symbols_admitted.
Print Assumptions ps_not_interleaving.
(* the compare and swap compares values *)
Print Assumptions free_is_taken.
Print Assumptions taken_is_not_taken.
Print Assumptions from_0.
Print Assumptions from_2.
Print Assumptions from_true.
(* evaluations that access nothing *)
Print Assumptions never_early.
Print Assumptions before_the_entry.
Print Assumptions store_first.
Print Assumptions operator_not_first.
Print Assumptions operator_between.
(* "alike" compares the type and, of a store part that succeeds, the value expected *)
Print Assumptions types_refused.
Print Assumptions types_admitted.
Print Assumptions expected_refused.
Print Assumptions expected_admitted.
Print Assumptions alike_verdicts.
(* guard() as four evaluations: M.2.6.6 and M.2.6.7 *)
Print Assumptions race_free_walls_sc.
Print Assumptions race_free_walls_text.
Print Assumptions write_back_walls.
Print Assumptions write_back_walls_text.
Print Assumptions race_free_one_sc.
Print Assumptions lock4_sc.
Print Assumptions four_position.
Print Assumptions four_order.
Print Assumptions walled_race_free.
Print Assumptions sb_race_free.
Print Assumptions ww_race_free.
Print Assumptions lock4_race_free.
Print Assumptions bare_races.
