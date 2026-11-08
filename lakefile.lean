import Lake
open Lake DSL

package «formlang-lean-bridge» where

lean_lib FormalAutomata where
  srcDir := "formal"
  roots := #[`Automata, `AutomataPath, `AutomataEpsilon, `AutomataIntegrated, `AutomataDeterminize]
