import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q]

theorem splitTargets_fold_coverage_test
    (A : FiniteDFA Q α)
    (targets : List (List (Option Q)))
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (state : Option Q) :
    (∃ piece ∈ pieces, state ∈ piece) ↔
      (∃ part ∈
        targets.foldl
          (fun currentPieces targetBlock =>
            alphabet.foldl
              (fun currentPieces symbol =>
                currentPieces.flatMap
                  (fun piece =>
                    splitBlockByTarget A piece targetBlock symbol))
              currentPieces)
          pieces,
        state ∈ part) := by
  induction targets generalizing pieces with
  | nil =>
      simp
  | cons targetBlock targets ih =>
      simp only [List.foldl_cons]
      exact
        (splitPieces_fold_coverage
          A alphabet pieces targetBlock state).trans
          (ih
            (alphabet.foldl
              (fun currentPieces symbol =>
                currentPieces.flatMap
                  (fun piece =>
                    splitBlockByTarget A piece targetBlock symbol))
              pieces))

end FormalAutomata.Minimize
