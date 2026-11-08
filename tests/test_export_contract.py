import pytest

from pyformlang.finite_automaton import (
    DeterministicFiniteAutomaton,
    EpsilonNFA,
    Epsilon,
    NondeterministicFiniteAutomaton,
    Symbol,
)

from formlang_lean_bridge import export_automaton
from tests.conftest import accepts_from_manifest


AUTOMATON_TYPES = [
    DeterministicFiniteAutomaton,
    NondeterministicFiniteAutomaton,
    EpsilonNFA,
]


def make_automaton(automaton_type):
    automaton = automaton_type()
    automaton.add_start_state("start")
    automaton.add_final_state("final")

    if automaton_type is EpsilonNFA:
        automaton.add_transition("start", Epsilon(), "middle")
        automaton.add_transition("middle", "used", "final")
    else:
        automaton.add_transition("start", "used", "final")

    # Pyformlang's public add_transition adds labels to the alphabet.
    # Add a declared symbol that deliberately has no transition.
    automaton._input_symbols.add(Symbol("unused"))
    return automaton


@pytest.mark.parametrize("automaton_type", AUTOMATON_TYPES)
def test_declared_but_unused_alphabet_symbol_is_exported(automaton_type):
    automaton = make_automaton(automaton_type)
    words = [["used"], ["unused"]]

    artifact = export_automaton(automaton, "DeclaredAlphabet", words)

    alphabet_reprs = {
        item["python_repr"] for item in artifact.manifest["alphabet"]
    }
    assert alphabet_reprs == {"'used'", "'unused'"}

    for word in words:
        assert accepts_from_manifest(artifact.manifest, word) == bool(
            automaton.accepts(word)
        )

    assert not accepts_from_manifest(artifact.manifest, ["unused"])


@pytest.mark.parametrize("automaton_type", AUTOMATON_TYPES)
def test_undeclared_transition_label_is_rejected(automaton_type):
    automaton = make_automaton(automaton_type)
    automaton._input_symbols.remove(Symbol("used"))

    with pytest.raises(ValueError, match="not in the declared alphabet"):
        export_automaton(automaton, "UndeclaredTransitionLabel")


class SameRepr:
    """Distinct hashable values that intentionally share one repr string."""

    def __init__(self, identity):
        self.identity = identity

    def __hash__(self):
        return hash(self.identity)

    def __eq__(self, other):
        return isinstance(other, SameRepr) and self.identity == other.identity

    def __repr__(self):
        return "<same-repr>"


def test_distinct_states_and_symbols_with_same_repr_keep_distinct_ids():
    left = SameRepr("left-state")
    right = SameRepr("right-state")
    first_symbol = SameRepr("first-symbol")
    second_symbol = SameRepr("second-symbol")

    automaton = NondeterministicFiniteAutomaton()
    automaton.add_transition(left, first_symbol, right)
    automaton.add_transition(right, second_symbol, left)
    automaton.add_start_state(left)
    automaton.add_final_state(right)

    artifact = export_automaton(automaton, "CollidingRepresentations")
    manifest = artifact.manifest

    assert len(manifest["states"]) == 2
    assert len({item["id"] for item in manifest["states"]}) == 2
    assert {item["python_repr"] for item in manifest["states"]} == {
        "<same-repr>"
    }

    assert len(manifest["alphabet"]) == 2
    assert len({item["id"] for item in manifest["alphabet"]}) == 2
    assert {item["python_repr"] for item in manifest["alphabet"]} == {
        "<same-repr>"
    }

    assert len(manifest["transitions"]) == 2
    assert len({edge["symbol"] for edge in manifest["transitions"]}) == 2
    assert len({edge["source"] for edge in manifest["transitions"]}) == 2
    assert len({edge["target"] for edge in manifest["transitions"]}) == 2

    with pytest.raises(ValueError, match="Ambiguous symbol repr"):
        accepts_from_manifest(manifest, [first_symbol])
