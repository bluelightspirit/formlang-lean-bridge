import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q]

theorem refinePartition_block_contained_test
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (part : List (Option Q))
    (state other : Option Q)
    (hpart : part ∈ refinePartition A partition)
    (hstate : state ∈ part)
    (hother : other ∈ part) :
    ∃ block ∈ partition,
      state ∈ block ∧ other ∈ block := by
  rcases List.mem_flatMap.mp hpart with
    ⟨block, hblock, hrefined⟩
  have hstate' :=
    (refineBlock_coverage A partition block state).mpr
      ⟨part, hrefined, hstate⟩
  have hother' :=
    (refineBlock_coverage A partition block other).mpr
      ⟨part, hrefined, hother⟩
  exact ⟨block, hblock, hstate', hother'⟩

end FormalAutomata.Minimize
