import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q] [DecidableEq α]

theorem splitBlock_parts_nonempty_test
    (A : FiniteDFA Q α)
    (block targetBlock part : List (Option Q))
    (symbol : α)
    (hpart : part ∈ splitBlockByTarget A block targetBlock symbol) :
    part ≠ [] := by
  simp only [splitBlockByTarget, List.mem_filter] at hpart
  rcases hpart with ⟨_, hnonempty⟩
  simpa using hnonempty

end FormalAutomata.Minimize
