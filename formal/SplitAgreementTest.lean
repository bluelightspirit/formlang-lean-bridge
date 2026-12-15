import AutomataMinimize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q]

theorem splitBlockByTarget_agreement_test
    (A : FiniteDFA Q α)
    (block targetBlock part : List (Option Q))
    (symbol : α)
    (hpart : part ∈ splitBlockByTarget A block targetBlock symbol)
    (left right : Option Q)
    (hleft : left ∈ part)
    (hright : right ∈ part) :
    (liftedTransition A left symbol ∈ targetBlock) =
      (liftedTransition A right symbol ∈ targetBlock) := by
  unfold splitBlockByTarget at hpart
  rcases List.mem_filter.mp hpart with ⟨hwhich, _⟩
  simp only [List.mem_cons, List.not_mem_nil] at hwhich
  rcases hwhich with hyes | hno
  · subst part
    have hl := (List.mem_filter.mp hleft).2
    have hr := (List.mem_filter.mp hright).2
    simp only [List.contains_iff_mem] at hl hr
    simp [hl, hr]
  · rcases hno with hno | hfalse
    · subst part
      have hl := (List.mem_filter.mp hleft).2
      have hr := (List.mem_filter.mp hright).2
      have hl' : targetBlock.contains (liftedTransition A left symbol) = false := by
        simpa using hl
      have hr' : targetBlock.contains (liftedTransition A right symbol) = false := by
        simpa using hr
      apply propext
      constructor
      · intro hmem
        have htrue : targetBlock.contains (liftedTransition A left symbol) = true :=
          List.contains_iff_mem.mpr hmem
        rw [hl'] at htrue
        contradiction
      · intro hmem
        have htrue : targetBlock.contains (liftedTransition A right symbol) = true :=
          List.contains_iff_mem.mpr hmem
        rw [hr'] at htrue
        contradiction
    · exact False.elim hfalse


theorem splitBlockByTarget_subset
    (A : FiniteDFA Q α)
    (block targetBlock part : List (Option Q))
    (symbol : α)
    (hpart : part ∈ splitBlockByTarget A block targetBlock symbol) :
    part ⊆ block := by
  intro state hstate
  unfold splitBlockByTarget at hpart
  rcases List.mem_filter.mp hpart with ⟨hparts, _⟩
  simp only [List.mem_cons, List.not_mem_nil] at hparts
  rcases hparts with hyes | hno
  · subst part
    exact (List.mem_filter.mp hstate).1
  · rcases hno with hno | hfalse
    · subst part
      exact (List.mem_filter.mp hstate).1
    · exact False.elim hfalse


theorem splitPieces_fold_transition_agreement
    (A : FiniteDFA Q α)
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (targetBlock part : List (Option Q))
    (hpart :
      part ∈
        alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          pieces)
    (left right : Option Q)
    (hleft : left ∈ part)
    (hright : right ∈ part)
    (symbol : α)
    (hsymbol : symbol ∈ alphabet) :
    (liftedTransition A left symbol ∈ targetBlock) =
      (liftedTransition A right symbol ∈ targetBlock) := by
  induction alphabet generalizing pieces with
  | nil =>
      simp at hsymbol
  | cons current rest ih =>
      simp only [List.foldl_cons] at hpart
      rcases List.mem_cons.mp hsymbol with heq | hrest
      · subst symbol
        obtain ⟨original, horiginal, hsub⟩ :=
          splitPieces_fold_sublist
            A rest
            (pieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock current))
            targetBlock part hpart
        rcases List.mem_flatMap.mp horiginal with
          ⟨source, hsource, hsplit⟩
        exact splitBlockByTarget_agreement_test
          A source targetBlock original current hsplit
          left right
          (hsub.subset hleft)
          (hsub.subset hright)
      · exact ih
          (pieces := pieces.flatMap
            (fun piece =>
              splitBlockByTarget A piece targetBlock current))
          hpart hrest


theorem refineBlock_piece_sublist_after_test
    (A : FiniteDFA Q α)
    (targetsBefore : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (targetsAfter : List (List (Option Q)))
    (block part : List (Option Q))
    (symbolsBefore symbolsAfter : List α)
    (symbol : α)
    (halphabet :
      A.alphabet = symbolsBefore ++ [symbol] ++ symbolsAfter)
    (hpart :
      part ∈
        refineBlock A
          (targetsBefore ++ [targetBlock] ++ targetsAfter)
          block) :
    ∃ source splitPart,
      splitPart ∈
        splitBlockByTarget A source targetBlock symbol ∧
      part.Sublist splitPart := by
  unfold refineBlock at hpart
  have houter :=
    splitTargets_fold_suffix_sublist
      A (targetsBefore ++ [targetBlock]) targetsAfter
      A.alphabet [block] part (by
        simpa [List.append_assoc] using hpart)
  obtain ⟨middle, hmiddle, hpartSub⟩ := houter

  let base :=
    targetsBefore.foldl
      (fun currentPieces target =>
        A.alphabet.foldl
          (fun currentPieces a =>
            currentPieces.flatMap
              (fun currentPiece =>
                splitBlockByTarget A currentPiece target a))
          currentPieces)
      [block]

  have hmiddle' :
      middle ∈
        (symbolsBefore ++ [symbol] ++ symbolsAfter).foldl
          (fun currentPieces a =>
            currentPieces.flatMap
              (fun currentPiece =>
                splitBlockByTarget A currentPiece targetBlock a))
          base := by
    simpa [base, List.foldl_append, List.foldl_cons,
      halphabet] using hmiddle

  obtain ⟨prefixPiece, hprefixPiece, hmiddlePrefix⟩ :=
    splitPieces_fold_suffix_sublist
      A symbolsBefore ([symbol] ++ symbolsAfter)
      base targetBlock middle (by
        simpa [List.append_assoc] using hmiddle')

  have hmiddleAfter :
      middle ∈
        ([symbol] ++ symbolsAfter).foldl
          (fun currentPieces a =>
            currentPieces.flatMap
              (fun currentPiece =>
                splitBlockByTarget A currentPiece targetBlock a))
          (symbolsBefore.foldl
            (fun currentPieces a =>
              currentPieces.flatMap
                (fun currentPiece =>
                  splitBlockByTarget A currentPiece targetBlock a))
            base) := by
    simpa [List.foldl_append] using hmiddle'

  obtain ⟨splitPart, hsplitPart, hmiddleSplit⟩ :=
    splitPieces_fold_suffix_sublist
      A [symbol] symbolsAfter
      (symbolsBefore.foldl
        (fun currentPieces a =>
          currentPieces.flatMap
            (fun currentPiece =>
              splitBlockByTarget A currentPiece targetBlock a))
        base)
      targetBlock middle hmiddleAfter

  have hsplit :
      splitPart ∈
        (symbolsBefore.foldl
          (fun currentPieces a =>
            currentPieces.flatMap
              (fun currentPiece =>
                splitBlockByTarget A currentPiece targetBlock a))
          base).flatMap
          (fun source =>
            splitBlockByTarget A source targetBlock symbol) := by
    simpa [List.foldl_cons, List.foldl_nil] using hsplitPart

  obtain ⟨source, hsource, hsplitOutput⟩ :=
    List.mem_flatMap.mp hsplit

  exact ⟨source, splitPart, hsplitOutput,
    hpartSub.trans hmiddleSplit⟩


theorem refineBlock_transition_agreement
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block part targetBlock : List (Option Q))
    (hpart : part ∈ refineBlock A partition block)
    (htarget : targetBlock ∈ partition)
    (symbol : α)
    (hsymbol : symbol ∈ A.alphabet)
    (left right : Option Q)
    (hleft : left ∈ part)
    (hright : right ∈ part) :
    (liftedTransition A left symbol ∈ targetBlock) =
      (liftedTransition A right symbol ∈ targetBlock) := by
  obtain ⟨targetsBefore, targetsAfter, htargets⟩ :=
    list_exists_append_singleton_of_mem
      partition targetBlock htarget

  obtain ⟨symbolsBefore, symbolsAfter, halphabet⟩ :=
    list_exists_append_singleton_of_mem
      A.alphabet symbol hsymbol

  obtain ⟨source, splitPart, hsplit, hsub⟩ :=
    refineBlock_piece_sublist_after_test
      A targetsBefore targetBlock targetsAfter block part
      symbolsBefore symbolsAfter symbol halphabet
      (by simpa [htargets] using hpart)

  exact splitBlockByTarget_agreement_test
    A source targetBlock splitPart symbol hsplit
    left right
    (hsub.subset hleft)
    (hsub.subset hright)


theorem refinePartition_transition_agreement
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (part targetBlock : List (Option Q))
    (hpart : part ∈ refinePartition A partition)
    (htarget : targetBlock ∈ partition)
    (symbol : α)
    (hsymbol : symbol ∈ A.alphabet)
    (left right : Option Q)
    (hleft : left ∈ part)
    (hright : right ∈ part) :
    (liftedTransition A left symbol ∈ targetBlock) =
      (liftedTransition A right symbol ∈ targetBlock) := by
  unfold refinePartition at hpart
  obtain ⟨block, hblock, hrefine⟩ :=
    List.mem_flatMap.mp hpart
  exact refineBlock_transition_agreement
    A partition block part targetBlock
    hrefine htarget symbol hsymbol left right hleft hright


theorem liftedRunFrom_empty
    (A : FiniteDFA Q α)
    (start : Option Q) :
    liftedRunFrom A start [] = start := by
  rfl

theorem liftedRunFrom_initial
    (A : FiniteDFA Q α)
    (word : List α) :
    liftedRunFrom A (some A.initial) word = liftedRun A word := by
  rfl


theorem liftedRunFrom_append
    (A : FiniteDFA Q α)
    (start : Option Q)
    (pre suffix : List α) :
    liftedRunFrom A start (pre ++ suffix) =
      liftedRunFrom A (liftedRunFrom A start pre) suffix := by
  simp [liftedRunFrom, List.foldl_append]


theorem initialPartition_empty_word_agreement
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (left right : Option Q)
    (hblock : block ∈ initialPartition A)
    (hleft : left ∈ block)
    (hright : right ∈ block) :
    liftedAccepting A (liftedRunFrom A left []) =
      liftedAccepting A (liftedRunFrom A right []) := by
  simpa [liftedRunFrom] using
    initialPartition_acceptance_consistent
      A block left right hblock hleft hright


theorem refinePartition_successors_share_block
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (part : List (Option Q))
    (symbol : α)
    (hpart : part ∈ refinePartition A partition)
    (hsymbol : symbol ∈ A.alphabet)
    (left right : Option Q)
    (hleft : left ∈ part)
    (hright : right ∈ part)
    (hleftCovered :
      ∃ block ∈ partition,
        liftedTransition A left symbol ∈ block) :
    ∃ block ∈ partition,
      liftedTransition A left symbol ∈ block ∧
      liftedTransition A right symbol ∈ block := by
  obtain ⟨block, hblock, hleftBlock⟩ := hleftCovered
  have hagree :=
    refinePartition_transition_agreement
      A partition part block hpart hblock
      symbol hsymbol left right hleft hright
  exact ⟨block, hblock, hleftBlock, by
    rwa [← hagree]⟩



theorem refinePartitionFuel_successors_share_block
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (part : List (Option Q))
    (symbol : α)
    (hpart :
      part ∈ refinePartitionFuel A (fuel + 1) partition)
    (hsymbol : symbol ∈ A.alphabet)
    (left right : Option Q)
    (hleft : left ∈ part)
    (hright : right ∈ part)
    (hleftCovered :
      ∃ block ∈ refinePartitionFuel A fuel partition,
        liftedTransition A left symbol ∈ block) :
    ∃ block ∈ refinePartitionFuel A fuel partition,
      liftedTransition A left symbol ∈ block ∧
      liftedTransition A right symbol ∈ block := by
  have hpart' :
      part ∈ refinePartition A
        (refinePartitionFuel A fuel partition) := by
    rw [refinePartitionFuel_succ_right] at hpart
    exact hpart
  obtain ⟨block, hblock, hleftBlock⟩ := hleftCovered
  have hagree :=
    refinePartition_transition_agreement
      A (refinePartitionFuel A fuel partition)
      part block hpart' hblock symbol hsymbol
      left right hleft hright
  exact ⟨block, hblock, hleftBlock, by
    rwa [← hagree]⟩


theorem refinePartitionFuel_cons_acceptance_agreement
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (part : List (Option Q))
    (symbol : α)
    (suffix : List α)
    (hpart :
      part ∈ refinePartitionFuel A (fuel + 1) partition)
    (hsymbol : symbol ∈ A.alphabet)
    (left right : Option Q)
    (hleft : left ∈ part)
    (hright : right ∈ part)
    (hleftCovered :
      ∃ block ∈ refinePartitionFuel A fuel partition,
        liftedTransition A left symbol ∈ block)
    (ih :
      ∀ block ∈ refinePartitionFuel A fuel partition,
        ∀ x y : Option Q,
          x ∈ block →
          y ∈ block →
          liftedAccepting A (liftedRunFrom A x suffix) =
            liftedAccepting A (liftedRunFrom A y suffix)) :
    liftedAccepting A (liftedRunFrom A left (symbol :: suffix)) =
      liftedAccepting A (liftedRunFrom A right (symbol :: suffix)) := by
  obtain ⟨block, hblock, hleftNext, hrightNext⟩ :=
    refinePartitionFuel_successors_share_block
      A fuel partition part symbol hpart hsymbol
      left right hleft hright hleftCovered
  rw [liftedRunFrom_cons, liftedRunFrom_cons]
  exact ih block hblock
    (liftedTransition A left symbol)
    (liftedTransition A right symbol)
    hleftNext hrightNext


theorem refinePartitionFuel_word_acceptance_agreement
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (fuel : Nat) :
    ∀ (word : List α), word.length ≤ fuel →
      (∀ symbol ∈ word, symbol ∈ A.alphabet) →
      ∀ (part : List (Option Q)),
        part ∈ refinePartitionFuel A fuel (initialPartition A) →
      ∀ left right : Option Q,
        left ∈ part → right ∈ part →
        liftedAccepting A (liftedRunFrom A left word) =
          liftedAccepting A (liftedRunFrom A right word) := by
  induction fuel with
  | zero =>
      intro word hlen hword part hpart left right hleft hright
      cases word with
      | nil =>
          exact refinePartitionFuel_preserves_acceptance_consistency
            A 0 (initialPartition A)
            (by
              intro block hblock x y hx hy
              exact initialPartition_acceptance_consistent
                A block x y hblock hx hy)
            part left right hpart hleft hright
      | cons symbol suffix =>
          simp at hlen
  | succ fuel ih =>
      intro word hlen hword part hpart left right hleft hright
      cases word with
      | nil =>
          exact refinePartitionFuel_preserves_acceptance_consistency
            A (fuel + 1) (initialPartition A)
            (by
              intro block hblock x y hx hy
              exact initialPartition_acceptance_consistent
                A block x y hblock hx hy)
            part left right hpart hleft hright
      | cons symbol suffix =>
          have hsymbol : symbol ∈ A.alphabet :=
            hword symbol (by simp)
          have hsuffix : ∀ item ∈ suffix, item ∈ A.alphabet := by
            intro item hitem
            exact hword item (by simp [hitem])
          have hleftInitial :=
            (refinePartitionFuel_coverage A (fuel + 1)
              (initialPartition A) left).mpr
              ⟨part, hpart, hleft⟩
          obtain ⟨initialBlock, hinitialBlock, hleftInitialMem⟩ :=
            hleftInitial
          have hleftReach :=
            initialPartition_block_subset_reachable
              A initialBlock hinitialBlock left hleftInitialMem
          have hnextReach :
              liftedTransition A left symbol ∈ reachableStates A :=
            reachableStates_contains_successor
              A hwf hleftReach hsymbol rfl
          have hnextInitial :=
            initialPartition_coverage A
              (liftedTransition A left symbol) hnextReach
          have hleftCovered :=
            (refinePartitionFuel_coverage A fuel
              (initialPartition A)
              (liftedTransition A left symbol)).mp hnextInitial
          obtain ⟨nextBlock, hnextBlock, hleftNext⟩ := hleftCovered
          obtain ⟨commonBlock, hcommonBlock, hleftNext', hrightNext'⟩ :=
            refinePartitionFuel_successors_share_block
              A fuel (initialPartition A) part symbol hpart hsymbol
              left right hleft hright
              ⟨nextBlock, hnextBlock, hleftNext⟩
          rw [liftedRunFrom_cons, liftedRunFrom_cons]
          have hsuffixLen : suffix.length ≤ fuel := by
            simpa using hlen
          exact ih suffix hsuffixLen hsuffix
            commonBlock hcommonBlock
            (liftedTransition A left symbol)
            (liftedTransition A right symbol)
            hleftNext' hrightNext'







end FormalAutomata.Minimize
