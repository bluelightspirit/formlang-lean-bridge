import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q]

theorem splitBlock_parts_disjoint_test
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α)
    (part other : List (Option Q))
    (state : Option Q)
    (hpart : part ∈ splitBlockByTarget A block targetBlock symbol)
    (hother : other ∈ splitBlockByTarget A block targetBlock symbol)
    (hne : part ≠ other)
    (hp : state ∈ part)
    (ho : state ∈ other) :
    False := by
  simp only [splitBlockByTarget, List.mem_filter] at hpart hother
  rcases hpart with ⟨hpchoice, _⟩
  rcases hother with ⟨hochoice, _⟩
  simp only [List.mem_cons] at hpchoice hochoice
  rcases hpchoice with hpYes | hpRest
  · rcases hochoice with hoYes | hoRest
    · exact hne (hpYes.trans hoYes.symm)
    · rcases hoRest with hoNo | hoEmpty
      · rw [hpYes] at hp
        rw [hoNo] at ho
        have hy := (List.mem_filter.mp hp).2
        have hn := (List.mem_filter.mp ho).2
        cases h : targetBlock.contains (liftedTransition A state symbol) <;>
          simp_all
      · cases hoEmpty
  · rcases hpRest with hpNo | hpEmpty
    · rcases hochoice with hoYes | hoRest
      · rw [hpNo] at hp
        rw [hoYes] at ho
        have hn := (List.mem_filter.mp hp).2
        have hy := (List.mem_filter.mp ho).2
        cases h : targetBlock.contains (liftedTransition A state symbol) <;>
          simp_all
      · rcases hoRest with hoNo | hoEmpty
        · exact hne (hpNo.trans hoNo.symm)
        · cases hoEmpty
    · cases hpEmpty

end FormalAutomata.Minimize
