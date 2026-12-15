import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q] [DecidableEq α]

theorem initial_accepting_rejecting_disjoint_test
    (A : FiniteDFA Q α)
    (state : Option Q) :
    state ∈ (reachableStates A).filter (liftedAccepting A) →
    state ∈ (reachableStates A).filter
      (fun s => !(liftedAccepting A s)) →
    False := by
  intro haccept hreject
  have hacceptValue := (List.mem_filter.mp haccept).2
  have hrejectValue := (List.mem_filter.mp hreject).2
  simp [hacceptValue] at hrejectValue

end FormalAutomata.Minimize
