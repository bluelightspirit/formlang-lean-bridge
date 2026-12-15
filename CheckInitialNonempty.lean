import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q] [DecidableEq α]

theorem initialPartition_blocks_nonempty_test
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (hblock : block ∈ initialPartition A) :
    block ≠ [] := by
  simp only [initialPartition, List.mem_filter] at hblock
  rcases hblock with ⟨_, hnonempty⟩
  simpa using hnonempty

end FormalAutomata.Minimize
