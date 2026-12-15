import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q]

theorem splitPieces_coverage_test
    (A : FiniteDFA Q α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (symbol : α)
    (state : Option Q) :
    (∃ piece ∈ pieces, state ∈ piece) ↔
      (∃ part ∈
        pieces.flatMap
          (fun piece => splitBlockByTarget A piece targetBlock symbol),
        state ∈ part) := by
  constructor
  · rintro ⟨piece, hpiece, hstate⟩
    obtain ⟨part, hpart, hmem⟩ :=
      splitBlock_coverage A piece targetBlock symbol state
        |>.mp hstate
    exact ⟨part, List.mem_flatMap.mpr ⟨piece, hpiece, hpart⟩, hmem⟩
  · rintro ⟨part, hpart, hstate⟩
    rcases List.mem_flatMap.mp hpart with ⟨piece, hpiece, hsplit⟩
    exact ⟨piece, hpiece,
      (splitBlock_coverage A piece targetBlock symbol state).mpr
        ⟨part, hsplit, hstate⟩⟩

end FormalAutomata.Minimize
