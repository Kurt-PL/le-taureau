# Le τ-reau

A model of §2.3 ("The ordering of τ") of the Kurt programming language specification 0.1, in Rocq. It
says which executions of a programme are admissible (`admissible_text`), proves the properties that the
annex (M.2.6) states of them, and comes with a small checker that lists the outcomes of a programme.

## What is proved

For programmes of loads, stores, compare and swap, fences and evaluations that access nothing, over finite
executions:

- **Values** (M.2.6.4): every value written or yielded lies in any set that holds the initial symbols
  and that the programme's operations do not leave.
- **Race-free programmes** (M.2.6.6): every complete admissible execution has the registers and storage
  of an interleaving.  `guard()` is here a fence with all four ordering properties, one evaluation for each
  (`race_free_walls_text`); nothing assumes that the four happen together.
- **Fully fenced programmes**, every access between two `guard()`, are race-free (`walled_race_free`), so the
  same holds of them.
- **Write-back** (M.2.6.7): a race-free programme's complete admissible execution has one with the same
  result in which no failing compare and swap stores.
- **Interleavings**: every complete interleaving is an admissible execution.
- **The checker's tests** (`text_checks_sound`, `text_checks_complete`, `text_refused`): where every
  course ends within `N` slots, what passes the tests at `N` is an execution of the text and what fails
  them is not; with finitely many symbols every execution of the text passes them at every `N` long
  enough.  For a list of valuations that stands for all of them; such a list exists under a bound on
  the cells per access and on the symbols.
- **Examples**, among them controls: a racy programme with an execution that no interleaving has, a
  lock built from fences of one property that is not race-free in the annex's sense, an execution that
  no order admits, through what a failed compare and swap conveys, and executions that each condition on
  early parts refuses.

The theorems are closed under the global context.

`admissible_text` states "certain to come to" for runs of a context. With finitely many symbols, which
the theorems about its executions take as a premise, each certainty is reached within one length, and
the proofs go by walks of that length (`Model.v`).

## Scope

`admissible_text` states the conditions of §2.3 for programmes of the four instructions above. That it
says what the specification says is established by reading, not by proof; `MAP.md` compares it with the
annex item by item. `Model.admissible` is a wider notion on walks that the proofs use. A non-atomic access is one instruction for each
of its reads or writes; an evaluation that accesses nothing and is no fence, the entry and the last return of
an execution context among them, is `IFn (FNone o)`.  Other σ operations and writes of the environment are
not covered; `MAP.md`
says where else the model is narrower than the programmes M.2.6.1 calls plain.

The checker's search, its choice of the symbols that valuations fill in, and its test that the walks stay
consistent are not proved. With `--wide` it searches `admissible`.

## Build and check

Requires the Rocq Prover 9.3.0 with its standard library (`Stdlib`); the checker also needs OCaml with
`ocamlfind` and `yojson`.

    ./build     # compiles theories/, three jobs at a time (JOBS=n to change)
    ./check     # assumptions, rocqchk on every module, the checker's tests

`./check assumptions`, `./check rocqchk` and `./check checker` run one part.

A programme for the checker is one line of JSON; see `checker/tests/`.

    checker/build && checker/drive --limit 30 checker/tests/hand.jsonl

## Layout

- `theories/Certain.v`: `admissible_text`. `Model.v`: walks. `Programmes.v`: programmes and
  interleavings. `Statements.v`: what the theorems speak of.
- `theories/Textual.v`: the theorems for `admissible_text`; `Unbounded.v`, `WriteBack.v`, `Fenced.v`,
  `Values.v`: their proofs.
- `theories/Walls.v`: races and M.2.6.6 and M.2.6.7 as the annex states them; `Unbounded.v` (`race_free_sc`) and
  the files it imports: the proof.  `Hole.v`: why no access passes a `guard()` that is not complete.
- `theories/Checker.v`, `CheckerSound.v`, `checker/`: the checker.
- `theories/Examples*.v`: examples and controls.

## Version

Follows §2.3 and M.2 of the specification 0.1 with §2.3.1 and §2.3.4 stated by "certain to come to". The specification is not final;
a change to either of the two is a reason to compare again.

See `LICENCE`.
