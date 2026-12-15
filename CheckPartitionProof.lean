import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q] [DecidableEq α]

theorem reachable_mem_initialPartition_test
    (A : FiniteDFA Q α)
    (state : Option Q)
    (hstate : state ∈ reachableStates A) :
    ∃ block ∈ initialPartition A, state ∈ block := by
  cases hvalue : liftedAccepting A state with
  | false =>
      let block := (reachableStates A).filter
        (fun s => !(liftedAccepting A s))
      have hmem : state ∈ block := by
        simp [block, hstate, hvalue]
      have hnonempty : block ≠ [] := List.ne_nil_of_mem hmem
      refine ⟨block, ?_, hmem⟩
      apply List.mem_filter.mpr
      constructor
      · simp [initialPartition, block]
      · cases hblock : block with
        | nil => contradiction
        | cons head tail => rfl
  | true =>
      let block := (reachableStates A).filter (fun s => liftedAccepting A s)
      have hmem : state ∈ block := by
        simp [block, hstate, hvalue]
      have hnonempty : block ≠ [] := List.ne_nil_of_mem hmem
      refine ⟨block, ?_, hmem⟩
      apply List.mem_filter.mpr
      constructor
      · simp [initialPartition, block]
      · cases hblock : block with
        | nil => contradiction
        | cons head tail => rfl

end FormalAutomata.Minimize
