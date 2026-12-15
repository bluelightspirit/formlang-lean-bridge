import Lake
open Lake DSL

package «formlang-lean-bridge» where

@[default_target]
lean_lib FormalAutomata where
  srcDir := "formal"
  roots := #[
    `Automata,
    `AutomataPath,
    `AutomataEpsilon,
    `AutomataIntegrated,
    `AutomataDeterminize,
    `AutomataMinimize
  ]
