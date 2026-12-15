import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q] [DecidableEq α]

theorem splitBlock_forward_test
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α)
    (state : Option Q)
    (hstate : state ∈ block) :
    ∃ part ∈ splitBlockByTarget A block targetBlock symbol,
      state ∈ part := by
  by_cases hdest :
      liftedTransition A state symbol ∈ targetBlock
  · let yes := block.filter
      (fun s => targetBlock.contains (liftedTransition A s symbol))
    have hmem : state ∈ yes := by
      apply List.mem_filter.mpr
      exact ⟨hstate, List.contains_iff_mem.mpr hdest⟩
    have hnotempty : (!yes.isEmpty) = true := by
      have hne : yes ≠ [] := List.ne_nil_of_mem hmem
      have hbool : yes.isEmpty ≠ true := by
        intro he
        exact hne (List.isEmpty_iff.mp he)
      cases hb : yes.isEmpty <;> simp_all
    refine ⟨yes, ?_, hmem⟩
    unfold splitBlockByTarget
    apply List.mem_filter.mpr
    exact ⟨by simp [yes], hnotempty⟩
  · let no := block.filter
      (fun s => !(targetBlock.contains (liftedTransition A s symbol)))
    have hmem : state ∈ no := by
      apply List.mem_filter.mpr
      exact ⟨hstate, by simp [List.contains_iff_mem, hdest]⟩
    have hnotempty : (!no.isEmpty) = true := by
      have hne : no ≠ [] := List.ne_nil_of_mem hmem
      have hbool : no.isEmpty ≠ true := by
        intro he
        exact hne (List.isEmpty_iff.mp he)
      cases hb : no.isEmpty <;> simp_all
    refine ⟨no, ?_, hmem⟩
    unfold splitBlockByTarget
    apply List.mem_filter.mpr
    exact ⟨by simp [no], hnotempty⟩


theorem splitBlock_backward_test
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α)
    (part : List (Option Q))
    (state : Option Q)
    (hpart : part ∈ splitBlockByTarget A block targetBlock symbol)
    (hstate : state ∈ part) :
    state ∈ block := by
  unfold splitBlockByTarget at hpart
  have hparts :
      part ∈
        [block.filter (fun s =>
          targetBlock.contains (liftedTransition A s symbol)),
         block.filter (fun s =>
          !(targetBlock.contains (liftedTransition A s symbol)))] := by
    exact (List.mem_filter.mp hpart).1
  simp only [List.mem_cons, List.mem_singleton] at hparts
  rcases hparts with heq | hrest
  · rw [heq] at hstate
    exact (List.mem_filter.mp hstate).1
  · rcases hrest with heq | hempty
    · rw [heq] at hstate
      exact (List.mem_filter.mp hstate).1
    · cases hempty

end FormalAutomata.Minimize
