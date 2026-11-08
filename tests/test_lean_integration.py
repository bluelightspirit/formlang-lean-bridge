import shutil
import subprocess
from pathlib import Path
import pytest
from pyformlang.finite_automaton import (
    NondeterministicFiniteAutomaton,
    EpsilonNFA,
    Epsilon,
)
from formlang_lean_bridge import export_automaton


@pytest.mark.lean
def test_generated_lean_module_compiles(tmp_path):
    lake = shutil.which("lake")
    project = Path(__file__).resolve().parents[1]
    if not lake:
        pytest.skip("Requires `lake` on PATH")
    nfa = NondeterministicFiniteAutomaton()
    nfa.add_transition("s", "a", "f")
    nfa.add_start_state("s")
    nfa.add_final_state("f")
    artifact = export_automaton(nfa, "BridgeCompile", [["a"], []])
    lean_file = tmp_path / "BridgeCompile.lean"
    lean_file.write_text(artifact.source, encoding="utf-8")
    result = subprocess.run(
        [lake, "env", "lean", str(lean_file)], cwd=project,
        capture_output=True, text=True, timeout=120,
    )
    assert result.returncode == 0, result.stdout + result.stderr


@pytest.mark.lean
def test_generated_epsilon_nfa_lean_module_compiles(tmp_path):
    lake = shutil.which("lake")
    project = Path(__file__).resolve().parents[1]
    if not lake:
        pytest.skip("Requires `lake` on PATH")

    enfa = EpsilonNFA()
    enfa.add_transitions([
        ("s", Epsilon(), "p"),
        ("p", "a", "f"),
        ("f", Epsilon(), "p"),
    ])
    enfa.add_start_state("s")
    enfa.add_final_state("f")

    artifact = export_automaton(
        enfa,
        "BridgeEpsilonCompile",
        [[], ["a"], ["a", "a"]],
    )
    lean_file = tmp_path / "BridgeEpsilonCompile.lean"
    lean_file.write_text(artifact.source, encoding="utf-8")

    result = subprocess.run(
        [lake, "env", "lean", str(lean_file)],
        cwd=project,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert result.returncode == 0, result.stdout + result.stderr
