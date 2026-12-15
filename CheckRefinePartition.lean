import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q]

theorem refinePartition_coverage_test
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (state : Option Q) :
    (∃ block ∈ partition, state ∈ block) ↔
      (∃ part ∈ refinePartition A partition,
        state ∈ part) := by
  unfold refinePartition
  constructor
  · rintro ⟨block, hblock, hstate⟩
    obtain ⟨part, hpart, hmem⟩ :=
      (refineBlock_coverage A partition block state).mp hstate
    exact ⟨part,
      List.mem_flatMap.mpr ⟨block, hblock, hpart⟩,
      hmem⟩
  · rintro ⟨part, hpart, hstate⟩
    rcases List.mem_flatMap.mp hpart with
      ⟨block, hblock, hrefined⟩
    exact ⟨block, hblock,
      (refineBlock_coverage A partition block state).mpr
        ⟨part, hrefined, hstate⟩⟩

end FormalAutomata.Minimize
