import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q]

theorem refineBlock_coverage_test
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block : List (Option Q))
    (state : Option Q) :
    state ∈ block ↔
      (∃ part ∈ refineBlock A partition block,
        state ∈ part) := by
  unfold refineBlock
  have h :=
    splitTargets_fold_coverage
      A partition A.alphabet [block] state
  simpa using h

end FormalAutomata.Minimize
