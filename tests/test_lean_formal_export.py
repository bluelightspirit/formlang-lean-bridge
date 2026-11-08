import random
import shutil
import subprocess
from pathlib import Path

import pytest
from pyformlang.finite_automaton import Epsilon, EpsilonNFA, Symbol

from formlang_lean_bridge import export_automaton


@pytest.mark.lean
def test_random_epsilon_nfas_match_formal_lean_semantics(tmp_path):
    lake = shutil.which("lake")
    project = Path(__file__).resolve().parents[1]

    if not lake:
        pytest.skip("Requires `lake` on PATH")

    rng = random.Random(20261107)
    alphabet = ["a", "b"]
    modules = []
    formal_checks = []

    for case in range(12):
        automaton = EpsilonNFA()
        states = [f"q{i}" for i in range(rng.randint(1, 5))]

        # Declare every state, including states with no useful outgoing edges.
        for state in states:
            automaton.add_transition(state, Epsilon(), state)

        # Preserve declared-but-unused alphabet symbols as well.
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
                if rng.random() < 0.22:
                    automaton.add_transition(source, Epsilon(), target)

                for symbol in alphabet:
                    if rng.random() < 0.22:
                        automaton.add_transition(source, symbol, target)

        words = [[]] + [
            [rng.choice(alphabet) for _ in range(rng.randint(0, 5))]
            for _ in range(12)
        ]

        namespace = f"FormalEpsilonCase{case}"
        artifact = export_automaton(automaton, namespace, words)
        modules.append(artifact.source.replace("import Std\n", "", 1))

        formal_namespace = f"FormalCrossCheckCase{case}"
        formal_checks.append(f"""
namespace {formal_namespace}

def formalAutomaton :
    FormalAutomata.Epsilon.ENFA Nat Nat where
  states := List.range {namespace}.stateCount
  alphabet := List.range {namespace}.symbolCount
  initial := {namespace}.startStates
  accepting := {namespace}.finalStates
  epsilon := fun q =>
    ({namespace}.epsilonTransitions.filter
      (fun edge => edge.1 == q)).map (fun edge => edge.2)
  transition := fun q a =>
    ({namespace}.transitions.filter
      (fun edge => edge.1 == q && edge.2.1 == a)).map
        (fun edge => edge.2.2)
""")

        for word in words:
            ids = [artifact.manifest["alphabet"][
                next(
                    i for i, item in enumerate(artifact.manifest["alphabet"])
                    if item["python_repr"] == repr(symbol)
                )
            ]["id"] for symbol in word]

            literal = "[" + ", ".join(str(value) for value in ids) + "]"
            formal_checks.append(
                f"example : {namespace}.accepts {literal} = "
                f"FormalAutomata.Epsilon.accepts formalAutomaton "
                f"{literal} := by decide"
            )

        formal_checks.append(f"end {formal_namespace}")

    source = (
        "import AutomataEpsilon\n"
        "set_option maxRecDepth 10000\n\n"
        + "\n".join(modules)
        + "\n"
        + "\n".join(formal_checks)
        + "\n"
    )

    lean_file = tmp_path / "FormalEpsilonDifferential.lean"
    lean_file.write_text(source, encoding="utf-8")

    result = subprocess.run(
        [lake, "env", "lean", str(lean_file)],
        cwd=project,
        capture_output=True,
        text=True,
        timeout=180,
    )

    assert result.returncode == 0, result.stdout + result.stderr
