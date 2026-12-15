import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q]

theorem splitPieces_fold_coverage_test
    (A : FiniteDFA Q α)
    (symbols : List α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (state : Option Q) :
    (∃ piece ∈ pieces, state ∈ piece) ↔
      (∃ part ∈
        symbols.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          pieces,
        state ∈ part) := by
  induction symbols generalizing pieces with
  | nil =>
      simp
  | cons symbol symbols ih =>
      simp only [List.foldl_cons]
      exact
        (splitPieces_coverage A pieces targetBlock symbol state).trans
          (ih
            (pieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol)))

end FormalAutomata.Minimize
