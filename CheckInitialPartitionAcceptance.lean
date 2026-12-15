import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q]

theorem initialPartition_acceptance_consistent_test
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (state other : Option Q)
    (hblock : block ∈ initialPartition A)
    (hstate : state ∈ block)
    (hother : other ∈ block) :
    liftedAccepting A state = liftedAccepting A other := by
  simp only [initialPartition, List.mem_filter] at hblock
  rcases hblock with ⟨hchoice, _⟩
  simp only [List.mem_cons] at hchoice
  rcases hchoice with hyes | hrest
  · rw [hyes] at hstate hother
    have hs := (List.mem_filter.mp hstate).2
    have ho := (List.mem_filter.mp hother).2
    simp_all
  · have hno : block =
        (reachableStates A).filter
          (fun s => !(liftedAccepting A s)) := by
      simpa using hrest
    rw [hno] at hstate hother
    have hs := (List.mem_filter.mp hstate).2
    have ho := (List.mem_filter.mp hother).2
    cases hs' : liftedAccepting A state <;>
      cases ho' : liftedAccepting A other <;>
      simp_all

end FormalAutomata.Minimize
