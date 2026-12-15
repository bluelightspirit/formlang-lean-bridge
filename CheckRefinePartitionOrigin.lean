import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q]

theorem refinePartition_origin_test
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (part : List (Option Q))
    (state : Option Q)
    (hpart : part ∈ refinePartition A partition)
    (hstate : state ∈ part) :
    ∃ block ∈ partition, state ∈ block := by
  rcases List.mem_flatMap.mp hpart with
    ⟨block, hblock, hrefined⟩
  exact ⟨block, hblock,
    (refineBlock_coverage A partition block state).mpr
      ⟨part, hrefined, hstate⟩⟩

end FormalAutomata.Minimize
