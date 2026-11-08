import itertools
import random
import shutil
import subprocess
from pathlib import Path

import pytest
from pyformlang.finite_automaton import Epsilon, EpsilonNFA, Symbol

from formlang_lean_bridge import export_automaton


@pytest.mark.lean
def test_python_epsilon_nfas_satisfy_formal_determinization_theorem(tmp_path):
    lake = shutil.which("lake")
    project = Path(__file__).resolve().parents[1]

    if not lake:
        pytest.skip("Requires `lake` on PATH")

    rng = random.Random(20261108)
    alphabet = ["a", "b"]
    modules = []
    checks = []

    for case in range(8):
        automaton = EpsilonNFA()
        states = [f"q{i}" for i in range(rng.randint(1, 5))]

        for state in states:
            automaton.add_transition(state, Epsilon(), state)

        for symbol in alphabet:
            automaton._input_symbols.add(Symbol(symbol))

        for state in states:
            if rng.random() < 0.5:
                automaton.add_start_state(state)
            if rng.random() < 0.4:
                automaton.add_final_state(state)

        if not automaton.start_states:
            automaton.add_start_state(states[0])

        for source in states:
            for target in states:
                if rng.random() < 0.25:
                    automaton.add_transition(source, Epsilon(), target)

                for symbol in alphabet:
                    if rng.random() < 0.25:
                        automaton.add_transition(source, symbol, target)

        words = [
            list(word)
            for size in range(4)
            for word in itertools.product(alphabet, repeat=size)
        ]

        namespace = f"DeterminizeCase{case}"
        artifact = export_automaton(automaton, namespace, words)
        modules.append(artifact.source.replace("import Std\n", "", 1))

        checks.append(f"""
namespace FormalDeterminizeCase{case}

open FormalAutomata.Epsilon

def formalAutomaton :
    ENFA (Fin ({namespace}.stateCount + 1))
         (Fin ({namespace}.symbolCount + 1)) where
  states := List.finRange ({namespace}.stateCount + 1)
  alphabet := List.finRange ({namespace}.symbolCount + 1)
  initial := {namespace}.startStates.map (Fin.ofNat ({namespace}.stateCount + 1))
  accepting := {namespace}.finalStates.map (Fin.ofNat ({namespace}.stateCount + 1))
  epsilon := fun q =>
    ({namespace}.epsilonTransitions.filter
      (fun edge => edge.1 == q.val)).map
        (fun edge => Fin.ofNat ({namespace}.stateCount + 1) edge.2)
  transition := fun q a =>
    ({namespace}.transitions.filter
      (fun edge => edge.1 == q.val && edge.2.1 == a.val)).map
        (fun edge => Fin.ofNat ({namespace}.stateCount + 1) edge.2.2)
""")

        for word in words:
            ids = [
                next(
                    item["id"]
                    for item in artifact.manifest["alphabet"]
                    if item["python_repr"] == repr(symbol)
                )
                for symbol in word
            ]
            literal = "[" + ", ".join(
                f"(Fin.ofNat ({namespace}.symbolCount + 1) {value})" for value in ids
            ) + "]"
            expected = bool(automaton.accepts(word))

            if expected:
                proof = f"""
example :
    DFA.accepts (determinize formalAutomaton) {literal} = true := by
  have hwf : WellFormed formalAutomaton := by
    simp [WellFormed, formalAutomaton]
  have hword :
      (a : Fin ({namespace}.symbolCount + 1)) →
      a ∈ {literal} → a ∈ formalAutomaton.alphabet := by
    decide
  have h := determinize_accepts_iff
    formalAutomaton hwf {literal} hword
  have hExpected :
      accepts formalAutomaton {literal} = true := by decide
  exact h.mpr hExpected
"""
            else:
                proof = f"""
example :
    DFA.accepts (determinize formalAutomaton) {literal} = false := by
  have hwf : WellFormed formalAutomaton := by
    simp [WellFormed, formalAutomaton]
  have hword :
      (a : Fin ({namespace}.symbolCount + 1)) →
      a ∈ {literal} → a ∈ formalAutomaton.alphabet := by
    decide
  have h := determinize_accepts_iff
    formalAutomaton hwf {literal} hword
  have hExpected :
      accepts formalAutomaton {literal} = false := by decide
  cases hD : DFA.accepts (determinize formalAutomaton) {literal} <;>
    simp_all
"""
            checks.append(proof)

        checks.append(f"end FormalDeterminizeCase{case}")

    source = (
        "import AutomataDeterminize\n"
        "set_option maxRecDepth 10000\n\n"
        + "\n".join(modules)
        + "\n"
        + "\n".join(checks)
        + "\n"
    )

    lean_file = tmp_path / "FormalDeterminizeDifferential.lean"
    lean_file.write_text(source, encoding="utf-8")

    result = subprocess.run(
        [lake, "env", "lean", str(lean_file)],
        cwd=project,
        capture_output=True,
        text=True,
        timeout=180,
    )

    assert result.returncode == 0, result.stdout + result.stderr
