# formlang-lean-bridge

A starter Python package connecting **Pyformlang** automata with **Lean 4**.
It exports finite automata to executable Lean definitions and can optionally
use **PyPantograph** to interact with Lean goals.

## Note

This is very time consuming for some phases to bridge together through ChatGPT sed'ing and Python inserting constantly, so this only is going to cover DFAs/NFAs unless someone wants to make a PR with more options like regex/CFGs/PDAs/turing machines/FSTs/etc.

As for why there's tons of lean files, you can thank ChatGPT for going down the rabbit hole of trying to make Mathlib4 DFA/NFA from scratch. Pretty sure it is better to just use those libraries then merge that with pyformlang, maybe doing the reverse of what pypantograph does as that basically lets you call lean 4 from python but not really the other way around as far as i'm aware. The end goal is supposed to bridge Pyformlang, Lean 4, and PyPantograph in terms of math, and have Typst/LaTeX/Lean 4 be available for symbol use in user preferences.

We are migrating this to https://github.com/bluelightspirit/fsm/tree/my-main/experiments/formlang-cslib-adapter-poc and going from scratch as this is too far in the wrong direction imo.

## Scope in 0.2.0

### Implemented

- DFA, NFA, and EpsilonNFA export from Pyformlang to self-contained Lean 4 definitions.
- Explicit integer encodings for states and alphabet symbols, with a JSON manifest containing descriptive metadata (`python_repr`) for the original values. The representation is not a reversible serialization.
- Support for multiple initial states and nondeterministic transitions.
- The declared alphabet is exported independently of transitions, so declared-but-unused symbols are retained; epsilon is represented separately from ordinary symbols.
- State and symbol identity uses Python equality and hashing, not `repr()`. Distinct values with identical representations retain distinct IDs.
- Transition endpoints must belong to the declared state set, and ordinary transition labels must belong to the declared alphabet.
- Executable Lean acceptance semantics for DFAs, NFAs, and epsilon-NFAs, including epsilon closure.
- Optional concrete acceptance checks generated as Lean `by decide` examples.
- Optional PyPantograph integration for loading definitions, inspecting declarations, and submitting propositions to Lean.
- Python/Lean differential tests and edge-case tests for exported automata.
- Python-side determinization and minimization, with bounded transformation and equivalence tests.

### Formal verification

The Lean formalization includes:

- NFA and DFA definitions and executable acceptance semantics.
- Subset construction and a finite canonical subset-DFA construction.
- A well-formedness predicate for NFAs.
- A proved acceptance-preservation theorem:

  `FormalAutomata.finite_subset_acceptance_preserved`

  This establishes that the finite subset DFA accepts the same words as its source NFA, provided the NFA is well-formed and the input word uses symbols from its declared alphabet.

- A concrete finite subset-construction example checked using the Lean compiler.
- Compiler-level checks for unfinished proofs (`sorryAx`) in the concrete theorem.

The formal acceptance-preservation result is narrower than a general proof of correctness for the entire Python-to-Lean export pipeline. The Lean theorem does not establish correctness for arbitrary Pyformlang objects or all possible exporter inputs.

### Exporter identity and ordering contract

Within an export, each distinct state or symbol under Python equality and hashing receives its own integer ID. The manifest's `python_repr` field is descriptive only: it is not guaranteed to be unique or reversible, and must not be used as an identity key.

IDs are ordered using the value's type module, type name, and representation. If distinct values have identical ordering keys, their encounter order is retained. Consequently, cross-run ID ordering is not guaranteed for arbitrary custom objects with tied keys when their encounter order is itself unstable (for example, values obtained from an unordered collection). This does not change the represented automaton language.

### Not implemented or not yet formally verified

- FST (finite-state transducer), CFG (context-free grammar), and PDA (pushdown automaton) export.
- A general formal proof that the Python exporter preserves the language of every supported Pyformlang automaton.
- A general Lean proof of minimization correctness.
- Formal equivalence proofs for every Python-side transformation and every possible input.

### Note for AI usage

For transparency purposes, the bulk of this has been vibecoded by ChatGPT. If you find any issues, feel free to make a pull request or issue. 

I do declare this as vibecoded instead of just "Permissive AI Policy" per https://codeberg.org/ethical-foss/ai-free-foss-alternatives#vibecoded since I have pretty much blindly told ChatGPT to bridge Pyformlang and PyPantograph together while asking it to make proofs to test if the gaps are bridged.

### Testing

The test suite covers Python export, Lean compilation, acceptance semantics, edge cases, differential testing, transformations, and optional PyPantograph integration.

The latest full test run completed with **32 passed and 3 skipped**. The skipped tests are optional PyPantograph tests requiring explicit configuration.

Lean and PyPantograph tests require their respective external tools and a configured Lean project.


## Install

```bash
python -m venv .venv
# activate the environment, then:
pip install -e .
```

For PyPantograph, install the version compatible with your Lean toolchain using
the instructions in its upstream repository:
https://github.com/stanford-centaur/PyPantograph

You also need Lean 4 and elan. The Lean toolchain used by your project must be
compatible with the installed PyPantograph version.

## Example

```python
from pyformlang.finite_automaton import NondeterministicFiniteAutomaton
from formlang_lean_bridge import export_automaton

nfa = NondeterministicFiniteAutomaton()
nfa.add_transitions([
    ("q0", "a", "q0"),
    ("q0", "a", "q1"),
    ("q1", "b", "q2"),
])
nfa.add_start_state("q0")
nfa.add_final_state("q2")

artifact = export_automaton(nfa, "ExampleNFA", words=[
    ["a", "b"],
    ["a"],
    [],
])
artifact.write("lean/ExampleNFA.lean")
print(artifact.manifest)
```

Compile the generated module from your Lean project:

```bash
lake env lean lean/ExampleNFA.lean
```

The generated module defines `stateCount`, `symbolCount`, `transitions`,
`startStates`, `finalStates`, `step`, `run`, and `accepts`.

## PyPantograph

The wrapper is deliberately optional because PyPantograph's API can vary by
release. See `pantograph.py`; it uses the upstream `pantograph.server.Server`
interface and exposes a small `prove_by_decide()` method. You may need to adapt its
constructor or result handling to the exact version installed.

```python
from formlang_lean_bridge import PantographVerifier

verifier = PantographVerifier(project_path=".")
result = verifier.prove_by_decide("ExampleNFA.accepts [0, 1] = true")
print(result)
```

Ensure the generated module is imported by the Lean project before submitting
qualified propositions to the server.

## What the generated checks prove

A generated `example ... := by decide` is checked by Lean's kernel for that
specific finite word and exported transition table. It does **not** by itself
prove that the exporter preserves the semantics of every Pyformlang automaton.
A general correctness theorem needs a formal relation between the source
automaton and its integer-encoded Lean representation.

## Development

```bash
pip install -e ".[dev]"
pytest
```
