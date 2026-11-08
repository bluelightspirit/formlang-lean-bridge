import AutomataEpsilon

namespace FormalAutomata.Epsilon

variable {Q α : Type} [DecidableEq Q]

/-- Enumerate every subset of a finite list of states. -/
def allSubsets {β : Type} : List β → List (List β)
  | [] => [[]]
  | a :: rest =>
      let subsets := allSubsets rest
      subsets ++ subsets.map (a :: ·)

/-- Normalize a subset using the order of the declared states. -/
def canonicalSubset (states subset : List Q) : List Q :=
  states.filter (fun q => q ∈ subset)

/-- Every canonical subset belongs to the finite subset enumeration. -/
theorem canonicalSubset_mem_allSubsets
    (states subset : List Q) :
    canonicalSubset states subset ∈ allSubsets states := by
  induction states with
  | nil =>
      simp [canonicalSubset, allSubsets]
  | cons a rest ih =>
      simp only [canonicalSubset, List.filter_cons]
      split
      · change a :: canonicalSubset rest subset ∈
          allSubsets rest ++ (allSubsets rest).map (a :: ·)
        apply List.mem_append.mpr
        right
        apply List.mem_map.mpr
        exact ⟨canonicalSubset rest subset, ih, rfl⟩
      · change canonicalSubset rest subset ∈
          allSubsets rest ++ (allSubsets rest).map (a :: ·)
        exact List.mem_append.mpr (Or.inl ih)

/-- A deterministic finite automaton over arbitrary state types. -/
structure DFA (S α : Type) where
  initial : S
  transition : S → α → S
  accepting : S → Bool

namespace DFA

/-- Execute a word in a DFA. -/
def run (A : DFA S α) (word : List α) : S :=
  word.foldl (fun current symbol => A.transition current symbol) A.initial

/-- Boolean acceptance for a DFA. -/
def accepts (A : DFA S α) (word : List α) : Bool :=
  A.accepting (A.run word)

end DFA

/--
The epsilon-NFA subset construction.

Each DFA state is a canonical list of ENFA states.
The initial state is epsilon-closed.
Each transition consumes one symbol and then computes
epsilon closure through the existing ENFA step function.
-/
def determinize (A : ENFA Q α) : DFA (List Q) α where
  initial := canonicalSubset A.states
    (epsilonClosure A A.initial)
  transition := fun current symbol =>
    canonicalSubset A.states (step A current symbol)
  accepting := fun subset =>
    subset.any (fun q => A.accepting.contains q)

/-- The determinized initial state belongs to the finite state space. -/
theorem determinize_initial_valid
    (A : ENFA Q α) :
    (determinize A).initial ∈ allSubsets A.states := by
  exact canonicalSubset_mem_allSubsets A.states
    (epsilonClosure A A.initial)

/-- Every determinized transition remains in the finite state space. -/
theorem determinize_transition_valid
    (A : ENFA Q α)
    (current : List Q)
    (symbol : α) :
    (determinize A).transition current symbol ∈
      allSubsets A.states := by
  exact canonicalSubset_mem_allSubsets A.states
    (step A current symbol)

/-- The determinized DFA has a finite, explicitly enumerable state space. -/
def determinizedStates (A : ENFA Q α) : List (List Q) :=
  allSubsets A.states

/-- The initial state is in the enumerated DFA state space. -/
theorem determinized_initial_in_states
    (A : ENFA Q α) :
    (determinize A).initial ∈ determinizedStates A := by
  exact determinize_initial_valid A

/-- All transitions stay inside the enumerated DFA state space. -/
theorem determinized_transition_in_states
    (A : ENFA Q α)
    (current : List Q)
    (symbol : α) :
    (determinize A).transition current symbol ∈
      determinizedStates A := by
  exact determinize_transition_valid A current symbol

end FormalAutomata.Epsilon

namespace FormalAutomata.Epsilon

variable {Q α : Type} [DecidableEq Q]

/-- Membership in a canonical subset means membership in both lists. -/
theorem mem_canonicalSubset_iff
    (states subset : List Q) (q : Q) :
    q ∈ canonicalSubset states subset ↔
      q ∈ states ∧ q ∈ subset := by
  simp [canonicalSubset]

end FormalAutomata.Epsilon

namespace FormalAutomata.Epsilon

variable {Q α : Type} [DecidableEq Q]

/-- Under well-formedness, canonicalization preserves the initial closure. -/
theorem determinize_initial_mem_iff
    (A : ENFA Q α)
    (hwf : WellFormed A)
    (q : Q) :
    q ∈ (determinize A).initial ↔
      q ∈ epsilonClosure A A.initial := by
  change q ∈ canonicalSubset A.states
    (epsilonClosure A A.initial) ↔
      q ∈ epsilonClosure A A.initial
  rw [mem_canonicalSubset_iff]
  constructor
  · intro h
    exact h.2
  · intro h
    have hstate : q ∈ A.states :=
      mem_epsilonClosureFuel_subset_states
        A hwf A.states.length A.initial
        (by
          intro p hp
          exact hwf.1 p hp)
        q
        (by simpa [epsilonClosure] using h)
    exact ⟨hstate, h⟩

end FormalAutomata.Epsilon

namespace FormalAutomata.Epsilon

variable {Q α : Type} [DecidableEq Q]

/-- Under well-formedness, canonicalization preserves each valid transition. -/
theorem determinize_transition_mem_iff
    (A : ENFA Q α)
    (hwf : WellFormed A)
    (current : List Q)
    (hcurrent : ∀ q, q ∈ current → q ∈ A.states)
    (a : α)
    (ha : a ∈ A.alphabet)
    (q : Q) :
    q ∈ (determinize A).transition current a ↔
      q ∈ step A current a := by
  change q ∈ canonicalSubset A.states (step A current a) ↔
    q ∈ step A current a
  rw [mem_canonicalSubset_iff]
  constructor
  · intro h
    exact h.2
  · intro h
    have hstate : q ∈ A.states :=
      mem_step_subset_states A hwf current hcurrent a ha q h
    exact ⟨hstate, h⟩

end FormalAutomata.Epsilon

namespace FormalAutomata.Epsilon

variable {Q α : Type} [DecidableEq Q]

/-- ENFA steps preserve membership equivalence between input lists. -/
theorem mem_step_congr
    (A : ENFA Q α)
    (hwf : WellFormed A)
    (current₁ current₂ : List Q)
    (h₁ : ∀ q, q ∈ current₁ → q ∈ A.states)
    (h₂ : ∀ q, q ∈ current₂ → q ∈ A.states)
    (heq : ∀ q, q ∈ current₁ ↔ q ∈ current₂)
    (a : α)
    (ha : a ∈ A.alphabet)
    (r : Q) :
    r ∈ step A current₁ a ↔
      r ∈ step A current₂ a := by
  rw [mem_step_iff A hwf current₁ h₁ a ha r]
  rw [mem_step_iff A hwf current₂ h₂ a ha r]
  constructor
  · rintro ⟨q, p, s, hq, hpre, hedge, hpost⟩
    exact ⟨q, p, s, (heq q).mp hq,
      hpre, hedge, hpost⟩
  · rintro ⟨q, p, s, hq, hpre, hedge, hpost⟩
    exact ⟨q, p, s, (heq q).mpr hq,
      hpre, hedge, hpost⟩

end FormalAutomata.Epsilon

namespace FormalAutomata.Epsilon

variable {Q α : Type} [DecidableEq Q]

/-- Every state in the determinized initial subset is declared. -/
theorem determinize_initial_subset_states
    (A : ENFA Q α)
    (hwf : WellFormed A) :
    ∀ q, q ∈ (determinize A).initial → q ∈ A.states := by
  intro q hq
  exact (mem_canonicalSubset_iff A.states
    (epsilonClosure A A.initial) q).mp
    (by
      change q ∈ canonicalSubset A.states
        (epsilonClosure A A.initial) at hq
      exact hq) |>.1

end FormalAutomata.Epsilon

namespace FormalAutomata.Epsilon

variable {Q α : Type} [DecidableEq Q]

/-- Every state in a determinized transition subset is declared. -/
theorem determinize_transition_subset_states
    (A : ENFA Q α)
    (current : List Q)
    (a : α) :
    ∀ q, q ∈ (determinize A).transition current a →
      q ∈ A.states := by
  intro q hq
  exact (mem_canonicalSubset_iff A.states
    (step A current a) q).mp
    (by
      change q ∈ canonicalSubset A.states
        (step A current a) at hq
      exact hq) |>.1

end FormalAutomata.Epsilon

namespace FormalAutomata.Epsilon

variable {Q α : Type} [DecidableEq Q]

/--
Running the determinized DFA from any subset equivalent to an
ENFA state list preserves reachable-state membership.
-/
theorem mem_determinize_foldl_iff
    (A : ENFA Q α)
    (hwf : WellFormed A)
    (word : List α)
    (hword : ∀ a, a ∈ word → a ∈ A.alphabet)
    (currentD currentE : List Q)
    (hD : ∀ q, q ∈ currentD → q ∈ A.states)
    (hE : ∀ q, q ∈ currentE → q ∈ A.states)
    (heq : ∀ q, q ∈ currentD ↔ q ∈ currentE)
    (r : Q) :
    r ∈ word.foldl
      (fun current symbol =>
        (determinize A).transition current symbol) currentD
      ↔
    r ∈ word.foldl
      (fun current symbol => step A current symbol) currentE := by
  induction word generalizing currentD currentE with
  | nil =>
      exact heq r
  | cons a rest ih =>
      simp only [List.foldl_cons]
      have ha : a ∈ A.alphabet :=
        hword a (by simp)
      have htail : ∀ b, b ∈ rest → b ∈ A.alphabet := by
        intro b hb
        exact hword b (List.mem_cons_of_mem a hb)
      let nextD := (determinize A).transition currentD a
      let nextE := step A currentE a
      have hDnext : ∀ q, q ∈ nextD → q ∈ A.states := by
        intro q hq
        exact determinize_transition_subset_states A currentD a q hq
      have hEnext : ∀ q, q ∈ nextE → q ∈ A.states := by
        intro q hq
        exact mem_step_subset_states A hwf currentE hE a ha q hq
      have heqnext : ∀ q, q ∈ nextD ↔ q ∈ nextE := by
        intro q
        change q ∈ (determinize A).transition currentD a ↔
          q ∈ step A currentE a
        exact (determinize_transition_mem_iff
          A hwf currentD hD a ha q).trans
          (mem_step_congr A hwf currentD currentE
            hD hE heq a ha q)
      exact ih htail nextD nextE hDnext hEnext heqnext

end FormalAutomata.Epsilon

namespace FormalAutomata.Epsilon

variable {Q α : Type} [DecidableEq Q]

/--
The determinized DFA and the original ENFA reach exactly
the same states for every word over the ENFA alphabet.
-/
theorem mem_determinize_run_iff
    (A : ENFA Q α)
    (hwf : WellFormed A)
    (word : List α)
    (hword : ∀ a, a ∈ word → a ∈ A.alphabet)
    (q : Q) :
    q ∈ DFA.run (determinize A) word ↔
      q ∈ run A word := by
  change q ∈ word.foldl
      (fun current symbol =>
        (determinize A).transition current symbol)
      (determinize A).initial ↔
    q ∈ word.foldl
      (fun current symbol => step A current symbol)
      (epsilonClosure A A.initial)
  apply mem_determinize_foldl_iff A hwf word hword
    (determinize A).initial
    (epsilonClosure A A.initial)
  · exact determinize_initial_subset_states A hwf
  · intro p hp
    exact mem_epsilonClosureFuel_subset_states
      A hwf A.states.length A.initial
      (by
        intro s hs
        exact hwf.1 s hs)
      p
      (by simpa [epsilonClosure] using hp)
  · exact determinize_initial_mem_iff A hwf

end FormalAutomata.Epsilon

namespace FormalAutomata.Epsilon

variable {Q α : Type} [DecidableEq Q]

/--
The determinized DFA accepts exactly the words accepted
by the original epsilon-NFA.
-/
theorem determinize_accepts_iff
    (A : ENFA Q α)
    (hwf : WellFormed A)
    (word : List α)
    (hword : ∀ a, a ∈ word → a ∈ A.alphabet) :
    DFA.accepts (determinize A) word = true ↔
      accepts A word = true := by
  change
    (DFA.run (determinize A) word).any
      (fun q => A.accepting.contains q) = true ↔
    (run A word).any
      (fun q => A.accepting.contains q) = true
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, haccept⟩
    exact ⟨q,
      (mem_determinize_run_iff A hwf word hword q).mp hq,
      haccept⟩
  · rintro ⟨q, hq, haccept⟩
    exact ⟨q,
      (mem_determinize_run_iff A hwf word hword q).mpr hq,
      haccept⟩

end FormalAutomata.Epsilon
