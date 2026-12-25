# The annex against the Rocq names

M.2 of the annex of the Kurt specification 0.1 states §2.3 as formulas. Each row compares one item with
this development. **equal**: the same condition or statement. **stronger**: the theorem says more than
the item. **narrower scope**: fewer programmes. The comparison is by reading; where a theorem is named it
is proved, but that a definition says what an item says is not.

The executions of the text are `admissible_text p S t wo` (`theories/Certain.v`): the programme `p`, the
set `S` of symbols that storage holds, the parts `t` in the order of happening and the cell orders `wo`.
The numbers of M.2.2 and M.2.5 are those of the items stated with "certain to come to".

| item | Rocq (file) | note |
|---|---|---|
| 2.1.1 evaluations, parts | `instr` (Programmes), `part`, `pk` (Model) | accesses, fences, and evaluations that access nothing (`IFn (FNone o)`); a non-atomic access is one instruction for each read or write |
| 2.1.2 kinds | `is_load`, `is_store` | a joint access is both |
| 2.1.3 order of happening | `trace` | a store part names its earlier load part |
| 2.1.4 early | `inorder = false` | not a part of the first incomplete evaluation |
| 2.1.5 observed write | `pobs`, `obs_okb`, `osym` | |
| 2.2.1 tied | `tiedb` | |
| 2.2.2 alike | `samesig`, `lacks` (`sameops`) | operands of the parts of a joint access: 2.3.4, the type among them; see "Alike" |
| 2.2.3 run, takes | `runs`, `goes`, `evaluation`, `take` (Certain) | a point at which nothing is performed is passed (`next_point`) |
| 2.2.4 yields, ways | `evaluation`, `read_yields`, `permitted` | |
| 2.2.5 certain | `cert` | "Q or certain" is written "certain where not Q" |
| 2.2.6 done, ready | `happened`, `takes`, `tied_done`, `operands`, `ready` | |
| 2.2.7 early | `en_place` | that the run can take `x` last, a store part only where alike, is what `takes` tests |
| 2.2.8 the two certainties of a load part | `en_fail` | |
| 2.2.9 load assumption | `en_load` | |
| 2.2.10, 2.2.11 | `read_yields`, `counted_sym`, `counted_okb` | |
| 2.3.1 to 2.3.5 fences | `kstep`, `prop1`, `guardk`, `repeated`, `mkacc` (Model) | an evaluation of a fence with (store, load) is `FW` of its property, or `FSl`; its effect is `guardk` |
| 2.4.1 to 2.4.7 cell and common order | `chain`, `fr`, `atomicb`, `celledges`, `comedges`, `edges6`; `ordered_iff` | |
| 2.4.8 finitely many reads | none | vacuous: traces are finite |
| 2.5.1, 2.5.2 permitted, store back | `permitted`, `complete`, `chk` | |
| 2.5.3 taking a store part, open | `evaluation` | |
| 2.5.4 outcome assumption, of a load part or of a point | `en_outcome`, `joint`, `en_holds`, the last clause of `admissible_text` | the two kinds are the keys `RT` and `RS` |
| 2.6.1 plain | `wf`, `cellful`, `prog` | finite executions |
| 2.6.2 to 2.6.7 | `ends`, `srunI`, `values_text`, `race_walls`, `race_free_walls_text`, `write_back_walls_text` | with the premise that the symbols are listed; `race` (Statements) has fewer races, `race_race_walls` |
| 2.6.10, the step | `interleaving_text` | |

Fully fenced programmes, which the annex does not state apart: `walled_race_free` with `race_free_walls_text`;
`fenced_sc_text` where each `guard()` is `FFull`.

## `guard()`

A `guard()` is a fence with all four ordering properties, one evaluation for each: four slots in a row
that hold `four 0` to `four 3` (`Programmes.v`), or the one slot of `FFull`, which is one evaluation tied to
everything.  `isw` finds the last slot of either.  In a finished execution a `guard()` has one time
(`gtm`, `GuardOrder.v`): the later of the first of its load side (load, load; load, store) and the first of
its store side (store, store; store, load).  An access before it has happened by then, but for a store
back (`guard_after`); an access after it happens later (`guard_before`).  A `guard()` that has a part at some
of its evaluations only is of no access that is ready (`barrier`, `Hole.v`).

## Evaluations that access nothing and are no fence

A literal, an operator, an access of no cell, the entry of a context and its last return are `IFn (FNone o)`
(`INop` is a slot at which nothing is performed).  It is a constructor of the type of the fences because,
like a fence, it is one part with no cell.  The text's demands on it are: that part shall happen after
every part of every evaluation before it (M.2.3.1: never early, `early_static`); it is tied to nothing
(M.2.2.1: `tiedb`, which gives it no ordering property), but to the one slot of `FFull`, which the text does not have; it writes, conveys and binds
nothing (`prop1`); it stands between two accesses as any evaluation does (M.2.6.5: `evaluated`); and two of
its parts are alike where both or neither are of σ operations and operation and operand values are the
same (M.2.2.2): `o` is the code of those, compared by `fk_eqb`.  An access that happens before it is
early.  In a programme that M.2.6.1 calls plain, what is performed does not depend on a signal, so a
signal received at an entry has no other trace here.  `ExamplesNothing.v`.

## The value a compare-and-swap expects

The expected operand of `ICas` is the code of a value: which Γ sequences represent it, any finite list
(`Programmes.vcode`, `represents`, `fits_exp`).  The joint access can succeed where the symbols its load
part observed are one of them (§8.6).  Two codes are two operand values; a programme writes one code for one
value.  `ExamplesValue.v`: a `bool` lock is taken from either representation of false and never from true.

## Alike

The text's words.  2.3.1: "Both are of accesses and have the same kinds, cells, and operand values."
2.3.4: "The operands of the load part are the object and the type that its load names. The operands of the
store part are the object, the type, and the value that its store names, and, where the joint access
succeeds, every operand of the operation that performs the joint access."  So the type is an operand of
every access, and the expected and new values are operands of a store part that succeeds.

| operand | in the model |
|---|---|
| object | the kind and the cells (`pk`) |
| type | the tag of `ILd`, `ISt`, `ICas` (`atype`, `Programmes.v`), carried by a part in `oty` |
| value stored | the values per cell of `KSt`, `KCs` (`pk`) |
| value expected, of a store part that succeeds | `oex` of the part against `eexp` of the evaluation |

A part is a `pk` and its `opx` (`Model.v`); `samesig` compares two parts, `lacks` a part and an
evaluation (`lacks_kcv` for kinds, cells and values written, `sameops` for the type and the value
expected).  Nothing is used of a type but whether two are the same.  The expected operand is the code of
a value, as below: two codes are two operand values.  The store part of a joint access that fails has
no expected operand (2.3.4 "where the joint access succeeds"); what 2.3.1 asks in addition of an
evaluation ready for one is `operands` (`Certain.v`).

`ExamplesAlike.v`: a part that happens before the load that chooses between two arms is of the text
where the arms load the same cell at one type (`types_admitted`) and not where they load it at two
(`types_refused`); and where the arms have compare-and-swaps of the same cell and new value that expect
one value (`expected_admitted`), not where they expect two, each permitting the success
(`expected_refused`).

The programmes of the checker's test files name one type, so those tests do not exercise the
comparison of types.

## The store part a run takes

An evaluation takes, with the load part of its joint access, the store part of that joint access where
it has happened (M.2.2.3), and so does as that part did (M.2.5.3): `evaluation`. The part judged is taken
only where it is alike (M.2.2.7): `takes`, through `lacks`.

## Beyond the items

A trace also has: `FFull` never early, which the text does not have, and one store part to a joint access (§2.3, "has a load part and can then have a store
part"). It records an outcome assumption once, while §2.3.4 lets a later part assume the same again. An
assumption made again changes no run, no certainty and no condition on runs (`again_goes`,
`again_certain`, `again_holds`, `again_failing`, in `Textual.v`); making it asks more of the part that
makes it and nothing of any other. So the record without it stands for the same execution.

## Symbols

`text_walked` uses that the symbols are listed: a certainty is then reached within one length in every
run. `values_text`, `fenced_sc_text`, `race_free_sc_text`, `write_back_text` and
`text_checks_complete` rest on it. `interleaving_text`, `calm_text` and `text_checks_sound` do not.
`cert_way` gives a length to one run without it. Values would need that for one valuation and fenced
programmes for one; their proofs ask `Model.run`, which wants one length for all. Race freedom and
write-back cut the programme at one length.

## The tests of the checker

`theories/Checker.v` states on walks of `N` slots what `admissible_text` asks to be certain of an early
part; `theories/CheckerSound.v` proves the tests against `admissible_text`. `theories/Courses.v` has
that a certainty reached course by course is reached at one length (`settled_iff_common`).

## Not covered

- Joint accesses other than compare and swap.
- σ operations: no signal in a valuation; the σ clause of "alike" (both or neither are of σ operations) holds vacuously.
- Writes of the environment.
- Liveness, and the rest of the specification.
- The search of the checker.
