import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q] [DecidableEq α]

theorem splitBlock_yes_no_disjoint_test
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α)
    (state : Option Q)
    (hyes :
      state ∈ block.filter (fun s =>
        targetBlock.contains (liftedTransition A s symbol)))
    (hno :
      state ∈ block.filter (fun s =>
        !(targetBlock.contains (liftedTransition A s symbol)))) :
    False := by
  have hy := (List.mem_filter.mp hyes).2
  have hn := (List.mem_filter.mp hno).2
  cases h : targetBlock.contains (liftedTransition A state symbol) <;>
    simp_all

end FormalAutomata.Minimize
