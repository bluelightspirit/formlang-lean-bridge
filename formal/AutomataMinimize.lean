import AutomataDeterminize

namespace FormalAutomata.Minimize

variable {Q α : Type} [DecidableEq Q]


theorem nodup_reverse
    {β : Type} {items : List β}
    (h : items.Nodup) : items.reverse.Nodup := by
  induction items with
  | nil =>
      simp
  | cons a rest ih =>
      have hparts := List.nodup_cons.mp h
      rw [List.reverse_cons]
      apply List.nodup_append.mpr
      refine ⟨ih hparts.2, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst y
      intro hxa
      exact hparts.1
        (List.mem_reverse.mp (hxa ▸ hx))

theorem eraseDupsBy_loop_nodup
    {β : Type} [BEq β] [ReflBEq β]
    (input acc : List β)
    (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop (fun x y => x == y) input acc).Nodup := by
  induction input generalizing acc with
  | nil =>
      exact nodup_reverse hacc
  | cons a rest ih =>
      rw [List.eraseDupsBy.loop.eq_def]
      change (match acc.any (fun x => a == x) with
        | true =>
            List.eraseDupsBy.loop (fun x y => x == y) rest acc
        | false =>
            List.eraseDupsBy.loop (fun x y => x == y) rest (a :: acc)).Nodup
      cases hany : acc.any (fun x => a == x) with
      | true =>
          simpa [hany] using ih acc hacc
      | false =>
          have hnew : (a :: acc).Nodup := by
            apply List.nodup_cons.mpr
            constructor
            · intro ha
              have htrue :
                  acc.any (fun x => a == x) = true :=
                List.any_eq_true.mpr
                  ⟨a, ha, ReflBEq.rfl⟩
              rw [hany] at htrue
              contradiction
            · exact hacc
          simpa [hany] using ih (a :: acc) hnew

theorem eraseDups_nodup
    {β : Type} [BEq β] [ReflBEq β]
    (items : List β) : items.eraseDups.Nodup := by
  change
    (List.eraseDupsBy.loop (fun x y => x == y) items []).Nodup
  exact eraseDupsBy_loop_nodup items [] List.nodup_nil

/-- A finite DFA with potentially missing transitions. -/
structure FiniteDFA (Q α : Type) where
  states : List Q
  alphabet : List α
  initial : Q
  accepting : List Q
  transition : Q → α → Option Q

/-- All declared states are unique. -/
def StatesUnique (A : FiniteDFA Q α) : Prop :=
  A.states.Nodup

/-- The DFA's initial, accepting, and transition states are declared. -/
def WellFormed (A : FiniteDFA Q α) : Prop :=
  A.initial ∈ A.states ∧
  (∀ q, q ∈ A.accepting → q ∈ A.states) ∧
  (∀ q a r, q ∈ A.states →
    a ∈ A.alphabet →
    A.transition q a = some r →
    r ∈ A.states)

/-- Lift a partial DFA transition function with an implicit sink. -/
def liftedTransition (A : FiniteDFA Q α) :
    Option Q → α → Option Q
  | none, _ => none
  | some q, symbol => A.transition q symbol

/-- The finite lifted state space, including the implicit sink. -/
def liftedStates (A : FiniteDFA Q α) : List (Option Q) :=
  none :: A.states.map some

/-- Expand a set of lifted states by one transition. -/
def reachableStep (A : FiniteDFA Q α)
    (current : List (Option Q)) : List (Option Q) :=
  (current ++ current.flatMap fun state =>
    A.alphabet.map (liftedTransition A state)).eraseDups

/-- Iterate reachability expansion for a bounded number of rounds. -/
def reachableStatesFuel (A : FiniteDFA Q α) :
    Nat → List (Option Q) → List (Option Q)
  | 0, current => current
  | fuel + 1, current =>
      reachableStep A (reachableStatesFuel A fuel current)

/-- Enumerate states reachable from the initial state. -/
def reachableStates (A : FiniteDFA Q α) : List (Option Q) :=
  reachableStatesFuel A (A.states.length + 1) [some A.initial]


/-- Every lifted transition from a declared state stays in the
finite lifted state space, provided its symbol is declared. -/
theorem liftedTransition_mem_liftedStates
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    {state : Option Q}
    (hstate : state ∈ liftedStates A)
    {symbol : α}
    (hsymbol : symbol ∈ A.alphabet) :
    liftedTransition A state symbol ∈ liftedStates A := by
  cases state with
  | none =>
      simp [liftedTransition, liftedStates]
  | some q =>
      have hq : q ∈ A.states := by
        simpa [liftedStates] using hstate
      cases hnext : A.transition q symbol with
      | none =>
          simp [liftedTransition, hnext, liftedStates]
      | some r =>
          have hr : r ∈ A.states :=
            hwf.2.2 q symbol r hq hsymbol hnext
          simp [liftedTransition, hnext, liftedStates, hr]

/-- One reachability expansion preserves membership in the
finite lifted state space. -/
theorem reachableStep_mem_liftedStates
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (current : List (Option Q))
    (hcurrent : ∀ state, state ∈ current →
      state ∈ liftedStates A) :
    ∀ state, state ∈ reachableStep A current →
      state ∈ liftedStates A := by
  intro state hstate
  simp only [reachableStep, List.mem_eraseDups] at hstate
  rcases List.mem_append.mp hstate with hcurrentState | hnext
  · exact hcurrent state hcurrentState
  · rcases List.mem_flatMap.mp hnext with
      ⟨source, hsource, hmapped⟩
    rcases List.mem_map.mp hmapped with
      ⟨symbol, hsymbol, rfl⟩
    exact liftedTransition_mem_liftedStates
      A hwf (hcurrent source hsource) hsymbol

/-- A reachability expansion retains every state already discovered. -/
theorem reachableStep_preserves_mem
    (A : FiniteDFA Q α)
    (current : List (Option Q))
    {state : Option Q}
    (hstate : state ∈ current) :
    state ∈ reachableStep A current := by
  simp [reachableStep, hstate]


/-- If a state is already discovered, every one-step successor
under a declared symbol is discovered by the next expansion. -/
theorem reachableStep_contains_successor
    (A : FiniteDFA Q α)
    (current : List (Option Q))
    {state next : Option Q}
    {symbol : α}
    (hstate : state ∈ current)
    (hsymbol : symbol ∈ A.alphabet)
    (hnext : liftedTransition A state symbol = next) :
    next ∈ reachableStep A current := by
  apply List.mem_eraseDups.mpr
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨state, hstate, ?_⟩
  apply List.mem_map.mpr
  exact ⟨symbol, hsymbol, hnext⟩

/-- Every declared-symbol successor of a state discovered
after `fuel` rounds appears after one more round. -/
theorem reachableStatesFuel_contains_successor
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (current : List (Option Q))
    {state next : Option Q}
    {symbol : α}
    (hstate : state ∈ reachableStatesFuel A fuel current)
    (hsymbol : symbol ∈ A.alphabet)
    (hnext : liftedTransition A state symbol = next) :
    next ∈ reachableStatesFuel A (fuel + 1) current := by
  simpa [reachableStatesFuel] using
    reachableStep_contains_successor A
      (reachableStatesFuel A fuel current)
      hstate hsymbol hnext

/-- Increasing the reachability fuel never removes a discovered state. -/
theorem reachableStatesFuel_monotone
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (current : List (Option Q))
    {state : Option Q}
    (hstate : state ∈ reachableStatesFuel A fuel current) :
    state ∈ reachableStatesFuel A (fuel + 1) current := by
  simpa [reachableStatesFuel] using
    reachableStep_preserves_mem A
      (reachableStatesFuel A fuel current) hstate

/-- Any state discovered at `fuel` remains discovered after
any additional number of reachability rounds. -/
theorem reachableStatesFuel_monotone_add
    (A : FiniteDFA Q α)
    (fuel extra : Nat)
    (current : List (Option Q))
    {state : Option Q}
    (hstate : state ∈ reachableStatesFuel A fuel current) :
    state ∈ reachableStatesFuel A (fuel + extra) current := by
  induction extra with
  | zero =>
      simpa only [Nat.add_zero] using hstate
  | succ extra ih =>
      have hnext :=
        reachableStatesFuel_monotone A (fuel + extra) current ih
      simpa only [Nat.add_succ] using hnext

/-- Every bounded reachability iteration remains inside the
finite lifted state space. -/
theorem reachableStatesFuel_mem_liftedStates
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (fuel : Nat)
    (current : List (Option Q))
    (hcurrent : ∀ state, state ∈ current →
      state ∈ liftedStates A) :
    ∀ state, state ∈ reachableStatesFuel A fuel current →
      state ∈ liftedStates A := by
  induction fuel generalizing current with
  | zero =>
      simpa [reachableStatesFuel] using hcurrent
  | succ fuel ih =>
      intro state hstate
      apply reachableStep_mem_liftedStates
        A hwf (reachableStatesFuel A fuel current)
      · intro next hnext
        exact ih current hcurrent next hnext
      · simpa [reachableStatesFuel] using hstate

/-- Every state discovered by bounded reachability belongs to
the finite lifted state space. -/
theorem reachableStates_mem_liftedStates
    (A : FiniteDFA Q α)
    (hwf : WellFormed A) :
    ∀ state, state ∈ reachableStates A →
      state ∈ liftedStates A := by
  apply reachableStatesFuel_mem_liftedStates
    A hwf (A.states.length + 1) [some A.initial]
  · intro state hstate
    simp only [List.mem_singleton] at hstate
    subst state
    simp [liftedStates, hwf.1]

/--
A data-valued walk through the lifted partial DFA.
Each edge records its alphabet symbol and transition proof.
-/
inductive DFAWalk (A : FiniteDFA Q α) :
    Option Q → Option Q → Type
  | nil (state : Option Q) :
      DFAWalk A state state
  | cons {state next target : Option Q}
      (symbol : α)
      (hsymbol : symbol ∈ A.alphabet)
      (htransition : liftedTransition A state symbol = next)
      (tail : DFAWalk A next target) :
      DFAWalk A state target

/-- Number of transitions in a DFA walk. -/
def DFAWalk.length {A : FiniteDFA Q α} :
    {state target : Option Q} →
    DFAWalk A state target → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ tail => tail.length + 1

/-- All states visited by a DFA walk, including both endpoints. -/
def DFAWalk.vertices {A : FiniteDFA Q α} :
    {state target : Option Q} →
    DFAWalk A state target → List (Option Q)
  | state, _, .nil _ => [state]
  | state, _, .cons _ _ _ tail => state :: tail.vertices


/-- Take the suffix of a walk beginning at a visited state. -/
def DFAWalk.suffixFrom {A : FiniteDFA Q α} :
    {state target start : Option Q} →
    (w : DFAWalk A state target) →
    start ∈ w.vertices →
    DFAWalk A start target
  | _, _, start, .nil state, h => by
      have heq : start = state := by
        simpa [DFAWalk.vertices] using h
      subst start
      exact DFAWalk.nil state
  | state, _, start, .cons symbol hsymbol htransition tail, h => by
      by_cases heq : start = state
      · subst start
        exact DFAWalk.cons symbol hsymbol htransition tail
      · have htail : start ∈ tail.vertices := by
          simp only [DFAWalk.vertices, List.mem_cons] at h
          rcases h with hhead | hrest
          · exact (heq hhead).elim
          · exact hrest
        exact DFAWalk.suffixFrom tail htail


/-- Taking a suffix never increases the length of a walk. -/
theorem DFAWalk.suffixFrom_length_le
    {A : FiniteDFA Q α}
    {state target start : Option Q}
    (w : DFAWalk A state target)
    (h : start ∈ w.vertices) :
    (w.suffixFrom h).length ≤ w.length := by
  induction w with
  | nil state =>
      have heq : start = state := by
        simpa [DFAWalk.vertices] using h
      subst start
      simp [DFAWalk.suffixFrom, DFAWalk.length]
  | @cons state next target symbol hsymbol htransition tail ih =>
      simp only [DFAWalk.vertices, List.mem_cons] at h
      by_cases heq : start = state
      · subst start
        simp [DFAWalk.suffixFrom, DFAWalk.length]
      · have htail : start ∈ tail.vertices := by
          rcases h with hhead | hrest
          · exact (heq hhead).elim
          · exact hrest
        have hle := ih htail
        simp [DFAWalk.suffixFrom, heq, DFAWalk.length]
        omega

/-- A suffix of a walk with no repeated vertices also has no
repeated vertices. -/
theorem DFAWalk.suffixFrom_nodup
    {A : FiniteDFA Q α}
    {state target start : Option Q}
    (w : DFAWalk A state target)
    (h : start ∈ w.vertices)
    (hnodup : w.vertices.Nodup) :
    (w.suffixFrom h).vertices.Nodup := by
  induction w with
  | nil state =>
      have heq : start = state := by
        simpa [DFAWalk.vertices] using h
      subst start
      simp [DFAWalk.suffixFrom, DFAWalk.vertices]
  | @cons state next target symbol hsymbol htransition tail ih =>
      have hnd :
          state ∉ tail.vertices ∧ tail.vertices.Nodup := by
        simpa [DFAWalk.vertices, List.nodup_cons] using hnodup
      rcases hnd with ⟨hnotin, htail⟩
      by_cases heq : start = state
      · subst start
        simpa [DFAWalk.suffixFrom, DFAWalk.vertices] using hnodup
      · have htail_start : start ∈ tail.vertices := by
          have hsplit : start = state ∨ start ∈ tail.vertices := by
            simpa [DFAWalk.vertices, List.mem_cons] using h
          rcases hsplit with hhead | hrest
          · exact False.elim (heq hhead)
          · exact hrest
        simpa [DFAWalk.suffixFrom, heq, DFAWalk.vertices] using
          ih htail_start htail

/-- Every vertex in a suffix was already a vertex of the original walk. -/
theorem DFAWalk.suffixFrom_vertices_subset
    {A : FiniteDFA Q α}
    {state target start : Option Q}
    (w : DFAWalk A state target)
    (h : start ∈ w.vertices) :
    (w.suffixFrom h).vertices ⊆ w.vertices := by
  induction w with
  | nil state =>
      have heq : start = state := by
        simpa [DFAWalk.vertices] using h
      subst start
      intro vertex hvertex
      simpa [DFAWalk.suffixFrom, DFAWalk.vertices] using hvertex
  | @cons state next target symbol hsymbol htransition tail ih =>
      by_cases heq : start = state
      · subst start
        intro vertex hvertex
        simpa [DFAWalk.suffixFrom, DFAWalk.vertices] using hvertex
      · have htail_start : start ∈ tail.vertices := by
          have hsplit : start = state ∨ start ∈ tail.vertices := by
            simpa [DFAWalk.vertices, List.mem_cons] using h
          rcases hsplit with hhead | hrest
          · exact False.elim (heq hhead)
          · exact hrest
        intro vertex hvertex
        have hvertex' : vertex ∈ (tail.suffixFrom htail_start).vertices := by
          simpa [DFAWalk.suffixFrom, heq, DFAWalk.vertices] using hvertex
        have hmem := ih htail_start hvertex'
        exact List.mem_cons_of_mem state hmem

/--
Every finite DFA walk can be replaced by a walk with the same
endpoints and no repeated vertices. The replacement uses only
vertices from the original walk.
-/
theorem DFAWalk.exists_nodup
    {A : FiniteDFA Q α}
    {state target : Option Q}
    (w : DFAWalk A state target) :
    ∃ w' : DFAWalk A state target,
      w'.vertices.Nodup ∧ w'.vertices ⊆ w.vertices := by
  induction w with
  | nil state =>
      exact ⟨DFAWalk.nil state, by simp [DFAWalk.vertices],
        by simp [DFAWalk.vertices]⟩
  | @cons state next target symbol hsymbol htransition tail ih =>
      obtain ⟨tail', htail_nodup, htail_subset⟩ := ih
      by_cases hcycle : state ∈ tail'.vertices
      · refine ⟨tail'.suffixFrom hcycle, ?_, ?_⟩
        · exact DFAWalk.suffixFrom_nodup tail' hcycle htail_nodup
        · intro vertex hvertex
          exact List.mem_cons_of_mem state
            (htail_subset
              (DFAWalk.suffixFrom_vertices_subset tail' hcycle hvertex))
      · refine ⟨DFAWalk.cons symbol hsymbol htransition tail', ?_, ?_⟩
        · simp only [DFAWalk.vertices, List.nodup_cons]
          exact ⟨hcycle, htail_nodup⟩
        · intro vertex hvertex
          simp only [DFAWalk.vertices, List.mem_cons] at hvertex ⊢
          rcases hvertex with hhead | htail
          · exact Or.inl hhead
          · exact Or.inr (htail_subset htail)

/-- The vertex list has exactly one more element than the walk length. -/
theorem DFAWalk.length_vertices
    {A : FiniteDFA Q α}
    {state target : Option Q}
    (w : DFAWalk A state target) :
    w.vertices.length = w.length + 1 := by
  induction w with
  | nil state =>
      simp [DFAWalk.vertices, DFAWalk.length]
  | @cons state next target symbol hsymbol htransition tail ih =>
      simp [DFAWalk.vertices, DFAWalk.length, ih]

/-- A walk with distinct vertices has at most one fewer edge than vertices. -/
theorem DFAWalk.nodup_length_bound
    {A : FiniteDFA Q α}
    {state target : Option Q}
    (w : DFAWalk A state target)
    (hnodup : w.vertices.Nodup) :
    w.length + 1 ≤ w.vertices.length := by
  rw [DFAWalk.length_vertices]
  exact Nat.le_refl _

/-- Every vertex of a well-formed DFA walk belongs to the
finite lifted state space, provided its first vertex does. -/
theorem DFAWalk.vertices_subset_liftedStates
    {A : FiniteDFA Q α}
    (hwf : WellFormed A)
    {state target : Option Q}
    (w : DFAWalk A state target)
    (hstart : state ∈ liftedStates A) :
    ∀ vertex, vertex ∈ w.vertices →
      vertex ∈ liftedStates A := by
  induction w with
  | nil state =>
      intro vertex hvertex
      simp only [DFAWalk.vertices, List.mem_singleton] at hvertex
      subst vertex
      exact hstart
  | @cons state next target symbol hsymbol htransition tail ih =>
      intro vertex hvertex
      simp only [DFAWalk.vertices, List.mem_cons] at hvertex
      rcases hvertex with hhead | htail
      · subst vertex
        exact hstart
      · have hnext : next ∈ liftedStates A := by
          rw [← htransition]
          exact liftedTransition_mem_liftedStates
            A hwf hstart hsymbol
        exact ih hnext vertex htail


/-- A walk with no repeated vertices cannot visit more states
than the finite lifted state space contains. -/
theorem DFAWalk.nodup_length_bound_by_states
    {A : FiniteDFA Q α}
    {target : Option Q}
    (w : DFAWalk A (some A.initial) target)
    (hwf : WellFormed A)
    (hnodup : w.vertices.Nodup) :
    w.length + 1 ≤ (liftedStates A).length := by
  have hsubset :=
    DFAWalk.vertices_subset_liftedStates
      hwf w (by
        simp [liftedStates, hwf.1])
  have hvertices :
      w.vertices.length ≤ (liftedStates A).length :=
    List.Nodup.length_le_of_subset hnodup
      (by
        intro vertex hvertex
        exact hsubset vertex hvertex)
  rw [DFAWalk.length_vertices] at hvertices
  exact hvertices


/-- A state reachable by exactly `fuel` declared-symbol transitions. -/
inductive ReachableWithin (A : FiniteDFA Q α) :
    Nat → Option Q → Prop
  | initial :
      ReachableWithin A 0 (some A.initial)
  | step {fuel : Nat} {state next : Option Q} {symbol : α} :
      ReachableWithin A fuel state →
      symbol ∈ A.alphabet →
      liftedTransition A state symbol = next →
      ReachableWithin A (fuel + 1) next

/--
Append a DFA walk to an existing exact-length reachability proof.
The resulting path length is the original fuel plus the walk length.
-/
theorem DFAWalk.toReachableWithin
    {A : FiniteDFA Q α}
    {start target : Option Q}
    (w : DFAWalk A start target) :
    ∀ {fuel : Nat},
      ReachableWithin A fuel start →
      ReachableWithin A (fuel + w.length) target := by
  induction w with
  | nil state =>
      intro fuel h
      simpa [DFAWalk.length] using h
  | @cons state next target symbol hsymbol htransition tail ih =>
      intro fuel h
      have hnext :
          ReachableWithin A (fuel + 1) next :=
        ReachableWithin.step h hsymbol htransition
      have htail := ih hnext
      simpa [DFAWalk.length, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using htail

/-- A state is reachable if some finite path leads to it. -/
inductive Reachable (A : FiniteDFA Q α) : Option Q → Prop
  | initial :
      Reachable A (some A.initial)
  | step {state next : Option Q} {symbol : α} :
      Reachable A state →
      symbol ∈ A.alphabet →
      liftedTransition A state symbol = next →
      Reachable A next

/-- Append one transition to the endpoint of an existing walk. -/
def DFAWalk.appendTransition
    {A : FiniteDFA Q α}
    {start current next : Option Q}
    (w : DFAWalk A start current)
    (symbol : α)
    (hsymbol : symbol ∈ A.alphabet)
    (htransition : liftedTransition A current symbol = next) :
    DFAWalk A start next :=
  match w with
  | .nil state =>
      .cons symbol hsymbol htransition (.nil next)
  | .cons first firstValid firstTransition tail =>
      .cons first firstValid firstTransition
        (tail.appendTransition symbol hsymbol htransition)

/-- Every reachable state has a data-valued walk from the initial state. -/
theorem reachable_exists_dfaWalk
    (A : FiniteDFA Q α)
    {target : Option Q}
    (hreachable : Reachable A target) :
    Nonempty (DFAWalk A (some A.initial) target) := by
  induction hreachable with
  | initial =>
      exact ⟨DFAWalk.nil (some A.initial)⟩
  | @step state next symbol hprevious hsymbol htransition ih =>
      obtain ⟨w⟩ := ih
      exact ⟨w.appendTransition symbol hsymbol htransition⟩

/-- Every exact-length path is an instance of unrestricted reachability. -/
theorem reachableWithin_implies_reachable
    (A : FiniteDFA Q α) :
    ∀ {fuel state}, ReachableWithin A fuel state →
      Reachable A state := by
  intro fuel state h
  induction h with
  | initial =>
      exact Reachable.initial
  | @step fuel state next symbol hprevious hsymbol htransition ih =>
      exact Reachable.step ih hsymbol htransition

/-- Every path of exactly `fuel` transitions is included in the
corresponding bounded reachability expansion. -/
theorem reachableWithin_mem_reachableStatesFuel
    (A : FiniteDFA Q α) :
    ∀ {fuel state}, ReachableWithin A fuel state →
      state ∈ reachableStatesFuel A fuel [some A.initial] := by
  intro fuel state hreachable
  induction hreachable with
  | initial =>
      simp [reachableStatesFuel]
  | @step fuel state next symbol hprevious hsymbol htransition ih =>
      simp only [reachableStatesFuel]
      apply List.mem_eraseDups.mpr
      apply List.mem_append.mpr
      right
      apply List.mem_flatMap.mpr
      refine ⟨state, ih, ?_⟩
      apply List.mem_map.mpr
      exact ⟨symbol, hsymbol, htransition⟩

/-- A path whose length fits the chosen fuel bound is included
in the final reachable-state enumeration. -/
theorem reachableWithin_mem_reachableStates_of_bound
    (A : FiniteDFA Q α)
    {fuel extra : Nat}
    {state : Option Q}
    (hreachable : ReachableWithin A fuel state)
    (hbound : A.states.length + 1 = fuel + extra) :
    state ∈ reachableStates A := by
  rw [reachableStates, hbound]
  exact reachableStatesFuel_monotone_add
    A fuel extra [some A.initial]
    (reachableWithin_mem_reachableStatesFuel A hreachable)

/-- Every member of a bounded reachability expansion is reachable. -/
theorem reachableStatesFuel_mem_reachable
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (current : List (Option Q))
    (hcurrent : ∀ state, state ∈ current → Reachable A state) :
    ∀ state, state ∈ reachableStatesFuel A fuel current →
      Reachable A state := by
  induction fuel generalizing current with
  | zero =>
      intro state hstate
      simpa [reachableStatesFuel] using hcurrent state hstate
  | succ fuel ih =>
      intro state hstate
      have hstep :
          state ∈ reachableStep A (reachableStatesFuel A fuel current) := by
        simpa [reachableStatesFuel] using hstate
      simp only [reachableStep, List.mem_eraseDups] at hstep
      rcases List.mem_append.mp hstep with hcurrentState | hnext
      · exact ih current hcurrent state hcurrentState
      · rcases List.mem_flatMap.mp hnext with
          ⟨source, hsource, hmapped⟩
        rcases List.mem_map.mp hmapped with
          ⟨symbol, hsymbol, htransition⟩
        exact Reachable.step (ih current hcurrent source hsource)
          hsymbol htransition

/-- Every state in the bounded reachable-state enumeration is reachable. -/
theorem reachableStates_mem_reachable
    (A : FiniteDFA Q α)
    {state : Option Q}
    (hstate : state ∈ reachableStates A) :
    Reachable A state := by
  unfold reachableStates at hstate
  exact reachableStatesFuel_mem_reachable
    A (A.states.length + 1) [some A.initial]
    (by
      intro item hitem
      simp only [List.mem_singleton] at hitem
      subst item
      exact Reachable.initial)
    state hstate

/--
Every state reachable by a finite path appears in the bounded
reachable-state enumeration of a well-formed finite DFA.
-/
theorem reachable_mem_reachableStates
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    {target : Option Q}
    (hreachable : Reachable A target) :
    target ∈ reachableStates A := by
  obtain ⟨w⟩ := reachable_exists_dfaWalk A hreachable
  obtain ⟨w', hnodup, _hsubset⟩ := DFAWalk.exists_nodup w
  have hlength :=
    DFAWalk.nodup_length_bound_by_states w' hwf hnodup
  have hround_bound :
      w'.length ≤ A.states.length + 1 := by
    have hle :
        w'.length ≤ (liftedStates A).length :=
      Nat.le_trans (Nat.le_succ _) hlength
    simpa [liftedStates] using hle
  let extra := A.states.length + 1 - w'.length
  have hbound :
      A.states.length + 1 = w'.length + extra := by
    dsimp [extra]
    exact (Nat.add_sub_of_le hround_bound).symm
  have hwithin : ReachableWithin A w'.length target := by
    simpa using
      (DFAWalk.toReachableWithin w' ReachableWithin.initial)
  exact reachableWithin_mem_reachableStates_of_bound
    A hwithin hbound

/-- The implicit sink is always rejecting. -/
def liftedAccepting (A : FiniteDFA Q α) : Option Q → Bool
  | none => false
  | some q => A.accepting.contains q

/--
The initial Moore partition separates reachable accepting and
rejecting states. Empty blocks are omitted.
-/
def initialPartition (A : FiniteDFA Q α) :
    List (List (Option Q)) :=
  ([ (reachableStates A).filter (liftedAccepting A),
     (reachableStates A).filter (fun state => !(liftedAccepting A state)) ]
    ).filter (fun block => !block.isEmpty)



/--
Every reachable state belongs to a nonempty block of the
initial accepting/rejecting partition.
-/
theorem reachable_mem_initialPartition
    (A : FiniteDFA Q α)
    (state : Option Q)
    (hstate : state ∈ reachableStates A) :
    ∃ block ∈ initialPartition A, state ∈ block := by
  cases hvalue : liftedAccepting A state with
  | false =>
      let block := (reachableStates A).filter
        (fun s => !(liftedAccepting A s))
      have hmem : state ∈ block := by
        simp [block, hstate, hvalue]
      have hnonempty : block ≠ [] := List.ne_nil_of_mem hmem
      refine ⟨block, ?_, hmem⟩
      apply List.mem_filter.mpr
      constructor
      · simp [block]
      · cases hblock : block with
        | nil => contradiction
        | cons head tail => rfl
  | true =>
      let block := (reachableStates A).filter
        (fun s => liftedAccepting A s)
      have hmem : state ∈ block := by
        simp [block, hstate, hvalue]
      have hnonempty : block ≠ [] := List.ne_nil_of_mem hmem
      refine ⟨block, ?_, hmem⟩
      apply List.mem_filter.mpr
      constructor
      · simp [block]
      · cases hblock : block with
        | nil => contradiction
        | cons head tail => rfl



/-- The initial partition contains at least one block. -/
theorem initialPartition_nonempty
    (A : FiniteDFA Q α)
    (hwf : WellFormed A) :
    initialPartition A ≠ [] := by
  have hreachable :
      some A.initial ∈ reachableStates A := by
    apply reachable_mem_reachableStates A hwf
    exact Reachable.initial
  obtain ⟨block, hblock, _hstate⟩ :=
    reachable_mem_initialPartition A (some A.initial) hreachable
  exact List.ne_nil_of_mem hblock

/--
No state can belong to both the accepting and rejecting
blocks of the initial partition.
-/
theorem initial_accepting_rejecting_disjoint
    (A : FiniteDFA Q α)
    (state : Option Q) :
    state ∈ (reachableStates A).filter (liftedAccepting A) →
    state ∈ (reachableStates A).filter
      (fun s => !(liftedAccepting A s)) →
    False := by
  intro haccept hreject
  have hacceptValue := (List.mem_filter.mp haccept).2
  have hrejectValue := (List.mem_filter.mp hreject).2
  simp [hacceptValue] at hrejectValue



/-- Every block in the initial partition is nonempty. -/
theorem initialPartition_blocks_nonempty
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (hblock : block ∈ initialPartition A) :
    block ≠ [] := by
  simp only [initialPartition, List.mem_filter] at hblock
  rcases hblock with ⟨_, hnonempty⟩
  simpa using hnonempty

/-- Reachable states are duplicate-free. -/
theorem reachableStates_nodup
    (A : FiniteDFA Q α) :
    (reachableStates A).Nodup := by
  change
    (reachableStep A
      (reachableStatesFuel A (A.states.length)
        [some A.initial])).Nodup
  unfold reachableStep
  exact eraseDups_nodup _

/-- Every block in the initial partition is duplicate-free. -/
theorem initialPartition_blocks_nodup
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (hblock : block ∈ initialPartition A) :
    block.Nodup := by
  unfold initialPartition at hblock
  rcases List.mem_filter.mp hblock with ⟨hmem, _⟩
  simp only [List.mem_cons, List.mem_singleton] at hmem
  rcases hmem with haccept | hreject
  · subst block
    exact (reachableStates_nodup A).filter _
  · rcases hreject with hreject | hfalse
    · subst block
      exact (reachableStates_nodup A).filter _
    · contradiction

/--
The filtered accepting/rejecting initial partition has no
duplicate blocks.
-/
theorem initialPartition_nodup
    (A : FiniteDFA Q α) :
    (initialPartition A).Nodup := by
  let acceptingBlock :=
    (reachableStates A).filter (liftedAccepting A)
  let rejectingBlock :=
    (reachableStates A).filter
      (fun state => !(liftedAccepting A state))
  unfold initialPartition
  change ([acceptingBlock, rejectingBlock].filter
    (fun block => !block.isEmpty)).Nodup
  by_cases haccept : acceptingBlock = []
  · by_cases hreject : rejectingBlock = []
    · simp [haccept, hreject]
    · simp [haccept, hreject]
  · by_cases hreject : rejectingBlock = []
    · simp [haccept, hreject]
    · have hdistinct : acceptingBlock ≠ rejectingBlock := by
        intro heq
        obtain ⟨state, hstate⟩ :=
          List.exists_mem_of_ne_nil acceptingBlock haccept
        have hrejectState : state ∈ rejectingBlock := by
          rw [← heq]
          exact hstate
        exact initial_accepting_rejecting_disjoint
          A state hstate hrejectState
      simp [haccept, hreject, hdistinct]

/--
Every reachable state belongs to the accepting or rejecting
block of the initial partition.
-/
theorem initialPartition_coverage
    (A : FiniteDFA Q α)
    (state : Option Q)
    (hreachable : state ∈ reachableStates A) :
    ∃ block ∈ initialPartition A, state ∈ block := by
  let acceptingBlock :=
    (reachableStates A).filter (liftedAccepting A)
  let rejectingBlock :=
    (reachableStates A).filter
      (fun item => !(liftedAccepting A item))
  by_cases haccept : liftedAccepting A state
  · have hmem : state ∈ acceptingBlock := by
      exact List.mem_filter.mpr ⟨hreachable, haccept⟩
    have hne : acceptingBlock ≠ [] :=
      List.ne_nil_of_mem hmem
    refine ⟨acceptingBlock, ?_, hmem⟩
    unfold initialPartition
    change acceptingBlock ∈
      [acceptingBlock, rejectingBlock].filter
        (fun block => !block.isEmpty)
    apply List.mem_filter.mpr
    constructor
    · simp
    · simpa using hne
  · have hmem : state ∈ rejectingBlock := by
      exact List.mem_filter.mpr ⟨hreachable, by simp [haccept]⟩
    have hne : rejectingBlock ≠ [] :=
      List.ne_nil_of_mem hmem
    refine ⟨rejectingBlock, ?_, hmem⟩
    unfold initialPartition
    change rejectingBlock ∈
      [acceptingBlock, rejectingBlock].filter
        (fun block => !block.isEmpty)
    apply List.mem_filter.mpr
    constructor
    · simp
    · simpa using hne

/--
Split one block according to whether a transition on a symbol
lands in the selected target block.
-/
def splitBlockByTarget
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α) :
    List (List (Option Q)) :=
  ([ block.filter (fun state =>
       targetBlock.contains (liftedTransition A state symbol)),
     block.filter (fun state =>
       !(targetBlock.contains (liftedTransition A state symbol))) ]
    ).filter (fun part => !part.isEmpty)


/--
If a nonempty block produces exactly one piece when split,
that piece is the original block.
-/
theorem splitBlockByTarget_eq_singleton_of_length_eq_one
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α)
    (hblock : block ≠ [])
    (hlen :
      (splitBlockByTarget A block targetBlock symbol).length = 1) :
    splitBlockByTarget A block targetBlock symbol = [block] := by
  let yes := block.filter (fun state =>
    targetBlock.contains (liftedTransition A state symbol))
  let no := block.filter (fun state =>
    !(targetBlock.contains (liftedTransition A state symbol)))

  have hcases : yes = [] ∨ no = [] := by
    by_cases hy : yes = []
    · exact Or.inl hy
    · by_cases hn : no = []
      · exact Or.inr hn
      · have htwo :
          ([yes, no].filter (fun part => !part.isEmpty)).length = 2 := by
          simp [hy, hn]
        have hone :
            ([yes, no].filter (fun part => !part.isEmpty)).length = 1 := by
          simpa [splitBlockByTarget, yes, no] using hlen
        omega

  rcases hcases with hy | hn
  · have hno : no = block := by
      apply List.filter_eq_self.mpr
      intro state hstate
      have hnot := (List.filter_eq_nil_iff.mp hy) state hstate
      change !(targetBlock.contains (liftedTransition A state symbol)) = true
      cases hdest : targetBlock.contains (liftedTransition A state symbol) with
      | false => rfl
      | true => exact False.elim (hnot hdest)
    change ([yes, no].filter (fun part => !part.isEmpty)) = [block]
    simp [hy, hno, hblock]

  · have hyes : yes = block := by
      apply List.filter_eq_self.mpr
      intro state hstate
      have hnot := (List.filter_eq_nil_iff.mp hn) state hstate
      change targetBlock.contains (liftedTransition A state symbol) = true
      cases hdest : targetBlock.contains (liftedTransition A state symbol) with
      | true => rfl
      | false =>
          have hfalse :
              (!targetBlock.contains (liftedTransition A state symbol)) = true := by
            rw [hdest]
            rfl
          exact False.elim (hnot hfalse)
    change ([yes, no].filter (fun part => !part.isEmpty)) = [block]
    simp [hn, hyes, hblock]


/--
When both sides of a split are nonempty, the split produces
exactly two blocks.
-/
theorem splitBlockByTarget_length_eq_two
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α)
    (hyes :
      block.filter (fun state =>
        targetBlock.contains (liftedTransition A state symbol)) ≠ [])
    (hno :
      block.filter (fun state =>
        !(targetBlock.contains (liftedTransition A state symbol))) ≠ []) :
    (splitBlockByTarget A block targetBlock symbol).length = 2 := by
  have hyesExists :
      ∃ x ∈ block, liftedTransition A x symbol ∈ targetBlock := by
    have hpos :
        0 < (block.filter (fun state =>
          targetBlock.contains (liftedTransition A state symbol))).length :=
      List.length_pos_iff.mpr hyes
    obtain ⟨x, hx, hpred⟩ := List.length_filter_pos_iff.mp hpos
    exact ⟨x, hx, by simpa using hpred⟩

  have hnoExists :
      ∃ x ∈ block, ¬ liftedTransition A x symbol ∈ targetBlock := by
    have hpos :
        0 < (block.filter (fun state =>
          !(targetBlock.contains (liftedTransition A state symbol)))).length :=
      List.length_pos_iff.mpr hno
    obtain ⟨x, hx, hpred⟩ := List.length_filter_pos_iff.mp hpos
    exact ⟨x, hx, by simpa using hpred⟩

  simp [splitBlockByTarget, hyesExists, hnoExists]



/--
Two states in the same piece whose transitions land on opposite
sides of a target block force a two-way split.
-/
theorem splitBlockByTarget_length_eq_two_of_distinction
    (A : FiniteDFA Q α)
    (piece targetBlock : List (Option Q))
    (symbol : α)
    (left right : Option Q)
    (hleft : left ∈ piece)
    (hright : right ∈ piece)
    (hyes : liftedTransition A left symbol ∈ targetBlock)
    (hno : liftedTransition A right symbol ∉ targetBlock) :
    (splitBlockByTarget A piece targetBlock symbol).length = 2 := by
  apply splitBlockByTarget_length_eq_two
  · intro h
    have hmem :
        left ∈ piece.filter
          (fun state =>
            targetBlock.contains (liftedTransition A state symbol)) := by
      apply List.mem_filter.mpr
      exact ⟨hleft, List.contains_iff_mem.mpr hyes⟩
    exact (List.ne_nil_of_mem hmem) h
  · intro h
    have hmem :
        right ∈ piece.filter
          (fun state =>
            !(targetBlock.contains (liftedTransition A state symbol))) := by
      apply List.mem_filter.mpr
      exact ⟨hright, by
        simp [List.contains_iff_mem, hno]⟩
    exact (List.ne_nil_of_mem hmem) h


/--
Every split produces a list without duplicate blocks.
The two complementary nonempty sides cannot be equal.
-/
theorem splitBlockByTarget_nodup
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α) :
    (splitBlockByTarget A block targetBlock symbol).Nodup := by
  let yes := block.filter (fun state =>
    targetBlock.contains (liftedTransition A state symbol))
  let no := block.filter (fun state =>
    !(targetBlock.contains (liftedTransition A state symbol)))
  change ([yes, no].filter (fun part => !part.isEmpty)).Nodup
  by_cases hyes : yes = []
  · by_cases hno : no = []
    · simp [hyes, hno]
    · have hno_nonempty : no.isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr hno
      simp [hyes, hno_nonempty]
  · by_cases hno : no = []
    · have hyes_nonempty : yes.isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr hyes
      simp [hno, hyes_nonempty]
    · have hne : yes ≠ no := by
        intro heq
        obtain ⟨state, hstate⟩ :=
          List.exists_mem_of_ne_nil yes hyes
        have hstateNo : state ∈ no := by
          rw [← heq]
          exact hstate
        have hy := (List.mem_filter.mp hstate).2
        have hn := (List.mem_filter.mp hstateNo).2
        cases hb : targetBlock.contains
            (liftedTransition A state symbol) <;>
          simp_all
      simp [hyes, hno, hne]

/--
All states in an initial partition block agree on acceptance.
-/
theorem initialPartition_acceptance_consistent
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (state other : Option Q)
    (hblock : block ∈ initialPartition A)
    (hstate : state ∈ block)
    (hother : other ∈ block) :
    liftedAccepting A state = liftedAccepting A other := by
  simp only [initialPartition, List.mem_filter] at hblock
  rcases hblock with ⟨hchoice, _⟩
  simp only [List.mem_cons] at hchoice
  rcases hchoice with hyes | hrest
  · rw [hyes] at hstate hother
    have hs := (List.mem_filter.mp hstate).2
    have ho := (List.mem_filter.mp hother).2
    simp_all
  · have hno : block =
        (reachableStates A).filter
          (fun s => !(liftedAccepting A s)) := by
      simpa using hrest
    rw [hno] at hstate hother
    have hs := (List.mem_filter.mp hstate).2
    have ho := (List.mem_filter.mp hother).2
    cases hs' : liftedAccepting A state <;>
      cases ho' : liftedAccepting A other <;>
      simp_all

/-- Every block produced by a split is nonempty. -/
theorem splitBlock_parts_nonempty
    (A : FiniteDFA Q α)
    (block targetBlock part : List (Option Q))
    (symbol : α)
    (hpart : part ∈ splitBlockByTarget A block targetBlock symbol) :
    part ≠ [] := by
  simp only [splitBlockByTarget, List.mem_filter] at hpart
  rcases hpart with ⟨_, hnonempty⟩
  simpa using hnonempty


/--
If both sides of a split are nonempty, each side is strictly
shorter than the original block.
-/
theorem splitBlock_parts_strictly_shorter
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α)
    (hyesNonempty :
      block.filter (fun state =>
        targetBlock.contains (liftedTransition A state symbol)) ≠ [])
    (hnoNonempty :
      block.filter (fun state =>
        !(targetBlock.contains (liftedTransition A state symbol))) ≠ []) :
    (block.filter (fun state =>
      targetBlock.contains (liftedTransition A state symbol))).length <
        block.length ∧
    (block.filter (fun state =>
      !(targetBlock.contains (liftedTransition A state symbol)))).length <
        block.length := by
  constructor
  · apply List.length_filter_lt_length_iff_exists.mpr
    obtain ⟨state, hstate, hno⟩ :=
      List.length_filter_pos_iff.mp
        (List.length_pos_iff.mpr hnoNonempty)
    exact ⟨state, hstate, by simpa using hno⟩
  · apply List.length_filter_lt_length_iff_exists.mpr
    obtain ⟨state, hstate, hyes⟩ :=
      List.length_filter_pos_iff.mp
        (List.length_pos_iff.mpr hyesNonempty)
    exact ⟨state, hstate, by simpa using hyes⟩


/--
Splitting every piece in a collection preserves nonemptiness
of all resulting pieces, provided the original pieces are nonempty.
-/
theorem splitPieces_preserves_nonempty
    (A : FiniteDFA Q α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (symbol : α)
    (hpieces : ∀ piece ∈ pieces, piece ≠ [])
    (part : List (Option Q))
    (hpart : part ∈
      pieces.flatMap
        (fun piece => splitBlockByTarget A piece targetBlock symbol)) :
    part ≠ [] := by
  rcases List.mem_flatMap.mp hpart with
    ⟨piece, hpiece, hsplit⟩
  exact splitBlock_parts_nonempty A piece targetBlock part symbol hsplit

/--
A split partitions its source block: every source state occurs in
a split part, and every state in a split part belongs to the source.
-/
theorem splitBlock_coverage
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α)
    (state : Option Q) :
    state ∈ block ↔
      (∃ part ∈ splitBlockByTarget A block targetBlock symbol,
        state ∈ part) := by
  constructor
  · intro hstate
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
        exact ⟨hstate, by simp [hdest]⟩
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
  · rintro ⟨part, hpart, hstate⟩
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


/--
Splitting a nonempty source block produces at least one output block.
-/
theorem splitBlockByTarget_nonempty
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α)
    (hblock : block ≠ []) :
    splitBlockByTarget A block targetBlock symbol ≠ [] := by
  cases block with
  | nil =>
      contradiction
  | cons state rest =>
      obtain ⟨part, hpart, _⟩ :=
        (splitBlock_coverage A (state :: rest) targetBlock symbol state).mp
          (by simp)
      exact List.ne_nil_of_mem hpart


/--
Splitting each nonempty piece produces at least as many pieces
as the original collection contained.
-/
theorem splitPieces_length_ge
    (A : FiniteDFA Q α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (symbol : α)
    (hpieces : ∀ piece ∈ pieces, piece ≠ []) :
    pieces.length ≤
      (pieces.flatMap
        (fun piece => splitBlockByTarget A piece targetBlock symbol)).length := by
  induction pieces with
  | nil =>
      simp
  | cons piece pieces ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have hhead := splitBlockByTarget_nonempty
        A piece targetBlock symbol (hpieces piece (by simp))
      have htail : ∀ p ∈ pieces, p ≠ [] := by
        intro p hp
        exact hpieces p (by simp [hp])
      have htailLength := ih htail
      have hheadLength :
          1 ≤ (splitBlockByTarget A piece targetBlock symbol).length :=
        List.length_pos_iff.mpr hhead
      omega


/--
Distinct nonempty parts produced by one split cannot share a state.
-/
theorem splitBlock_parts_disjoint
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

/--
A collection of blocks is pairwise disjoint when distinct blocks
cannot contain the same state.
-/
def BlocksPairwiseDisjoint
    (blocks : List (List (Option Q))) : Prop :=
  ∀ block ∈ blocks, ∀ other ∈ blocks,
    block ≠ other →
      ∀ state, state ∈ block → state ∈ other → False


/--
The accepting and rejecting blocks form a pairwise-disjoint
initial partition.
-/
theorem initialPartition_pairwise_disjoint
    (A : FiniteDFA Q α) :
    BlocksPairwiseDisjoint (initialPartition A) := by
  intro block hblock other hother hne state hstate hotherState
  simp only [initialPartition, List.mem_filter] at hblock hother
  rcases hblock with ⟨hblockChoice, _⟩
  rcases hother with ⟨hotherChoice, _⟩
  simp only [List.mem_cons] at hblockChoice hotherChoice
  rcases hblockChoice with hblockAccept | hblockRest
  · rcases hotherChoice with hotherAccept | hotherRest
    · exact hne (hblockAccept.trans hotherAccept.symm)
    · rcases hotherRest with hotherReject | hnil
      · rw [hblockAccept] at hstate
        rw [hotherReject] at hotherState
        exact initial_accepting_rejecting_disjoint
          A state hstate hotherState
      · cases hnil
  · rcases hblockRest with hblockReject | hnil
    · rcases hotherChoice with hotherAccept | hotherRest
      · rw [hblockReject] at hstate
        rw [hotherAccept] at hotherState
        exact initial_accepting_rejecting_disjoint
          A state hotherState hstate
      · rcases hotherRest with hotherReject | hnil
        · exact hne (hblockReject.trans hotherReject.symm)
        · cases hnil
    · cases hnil

/--
Splitting every block in a pairwise-disjoint collection preserves
pairwise disjointness.
-/
theorem splitPieces_preserves_pairwise_disjointness
    (A : FiniteDFA Q α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (symbol : α)
    (hdisjoint : BlocksPairwiseDisjoint pieces)
    (part other : List (Option Q))
    (state : Option Q)
    (hpart : part ∈
      pieces.flatMap
        (fun piece => splitBlockByTarget A piece targetBlock symbol))
    (hother : other ∈
      pieces.flatMap
        (fun piece => splitBlockByTarget A piece targetBlock symbol))
    (hne : part ≠ other)
    (hp : state ∈ part)
    (ho : state ∈ other) :
    False := by
  rcases List.mem_flatMap.mp hpart with
    ⟨piece, hpiece, hsplit⟩
  rcases List.mem_flatMap.mp hother with
    ⟨otherPiece, hotherPiece, hotherSplit⟩
  by_cases hpq : piece = otherPiece
  · subst otherPiece
    exact splitBlock_parts_disjoint
      A piece targetBlock symbol part other state
      hsplit hotherSplit hne hp ho
  · have hpSource :=
      (splitBlock_coverage A piece targetBlock symbol state).mpr
        ⟨part, hsplit, hp⟩
    have hoSource :=
      (splitBlock_coverage A otherPiece targetBlock symbol state).mpr
        ⟨other, hotherSplit, ho⟩
    exact hdisjoint piece hpiece otherPiece hotherPiece
      hpq state hpSource hoSource

/--
Splitting every piece preserves Nodup when the input pieces are
Nodup, nonempty, and pairwise disjoint.
-/
theorem splitPieces_preserves_nodup
    (A : FiniteDFA Q α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (symbol : α)
    (hnodup : pieces.Nodup)
    (hdisjoint : BlocksPairwiseDisjoint pieces)
    (hpieces : ∀ piece ∈ pieces, piece ≠ []) :
    (pieces.flatMap
      (fun piece =>
        splitBlockByTarget A piece targetBlock symbol)).Nodup := by
  induction pieces with
  | nil =>
      simp
  | cons piece pieces ih =>
      simp only [List.flatMap_cons]
      have hhead := List.nodup_cons.mp hnodup
      have hnodupTail : pieces.Nodup := hhead.2
      have hheadNotTail : piece ∉ pieces := hhead.1
      have hdisjointTail : BlocksPairwiseDisjoint pieces := by
        intro block hb other ho hne state hp hother
        exact hdisjoint block (by simp [hb])
          other (by simp [ho]) hne state hp hother
      have hpiecesTail : ∀ item ∈ pieces, item ≠ [] := by
        intro item hi
        exact hpieces item (by simp [hi])
      have htail := ih hnodupTail hdisjointTail hpiecesTail
      apply List.nodup_append.mpr
      refine ⟨splitBlockByTarget_nodup A piece targetBlock symbol,
        htail, ?_⟩
      intro part hpart other hother heq
      subst other
      rcases List.mem_flatMap.mp hother with
        ⟨otherPiece, hotherPiece, hotherSplit⟩
      have hpartNonempty :=
        splitBlock_parts_nonempty
          A piece targetBlock part symbol hpart
      obtain ⟨state, hstate⟩ :=
        List.exists_mem_of_ne_nil part hpartNonempty
      have hstateSource :=
        (splitBlock_coverage A piece targetBlock symbol state).mpr
          ⟨part, hpart, hstate⟩
      have hstateOther :=
        (splitBlock_coverage A otherPiece targetBlock symbol state).mpr
          ⟨part, hotherSplit, hstate⟩
      have hsourceNe : piece ≠ otherPiece := by
        intro heqSource
        subst otherPiece
        exact hheadNotTail hotherPiece
      exact hdisjoint piece (by simp)
        otherPiece (by simp [hotherPiece]) hsourceNe state
        hstateSource hstateOther

/--
Repeated splitting over an alphabet preserves pairwise disjointness.
-/
theorem splitPieces_fold_preserves_pairwise_disjointness
    (A : FiniteDFA Q α)
    (symbols : List α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (hdisjoint : BlocksPairwiseDisjoint pieces) :
    BlocksPairwiseDisjoint
      (symbols.foldl
        (fun currentPieces symbol =>
          currentPieces.flatMap
            (fun piece =>
              splitBlockByTarget A piece targetBlock symbol))
        pieces) := by
  induction symbols generalizing pieces with
  | nil =>
      simpa using hdisjoint
  | cons symbol symbols ih =>
      simp only [List.foldl_cons]
      apply ih
      intro block hblock other hother hne state hp ho
      exact splitPieces_preserves_pairwise_disjointness
        A pieces targetBlock symbol hdisjoint
        block other state hblock hother hne hp ho

/--
Splitting every piece in a collection preserves the collection's
overall state coverage.
-/
theorem splitPieces_coverage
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
      (splitBlock_coverage A piece targetBlock symbol state).mp hstate
    exact ⟨part, List.mem_flatMap.mpr ⟨piece, hpiece, hpart⟩, hmem⟩
  · rintro ⟨part, hpart, hstate⟩
    rcases List.mem_flatMap.mp hpart with ⟨piece, hpiece, hsplit⟩
    exact ⟨piece, hpiece,
      (splitBlock_coverage A piece targetBlock symbol state).mpr
        ⟨part, hsplit, hstate⟩⟩

/--
Flat-mapping a nonempty output for every input cannot decrease
the length of the input list.
-/
theorem flatMap_length_ge
    {β γ : Type}
    (items : List β)
    (f : β → List γ)
    (h : ∀ item ∈ items, 1 ≤ (f item).length) :
    items.length ≤ (items.flatMap f).length := by
  induction items with
  | nil =>
      simp
  | cons item rest ih =>
      simp only [List.flatMap_cons, List.length_append,
        List.length_cons]
      have hhead : 1 ≤ (f item).length :=
        h item (by simp)
      have htail : ∀ x ∈ rest, 1 ≤ (f x).length := by
        intro x hx
        exact h x (by simp [hx])
      have hrest := ih htail
      omega

/--
If every input produces at least one output and one selected
input produces at least two, flatMap strictly increases length.
-/
theorem flatMap_length_gt_of_mem
    {β γ : Type}
    (items : List β)
    (f : β → List γ)
    (special : β)
    (hspecial : special ∈ items)
    (hall : ∀ item ∈ items, 1 ≤ (f item).length)
    (hstrict : 2 ≤ (f special).length) :
    items.length < (items.flatMap f).length := by
  induction items with
  | nil =>
      simp at hspecial
  | cons item rest ih =>
      simp only [List.flatMap_cons, List.length_append,
        List.length_cons]
      rcases List.mem_cons.mp hspecial with heq | hrest
      · subst special
        have hhead := hstrict
        have htail : ∀ x ∈ rest, 1 ≤ (f x).length := by
          intro x hx
          exact hall x (by simp [hx])
        have hrest := flatMap_length_ge rest f htail
        omega
      · have hhead : 1 ≤ (f item).length :=
          hall item (by simp)
        have htail : ∀ x ∈ rest, 1 ≤ (f x).length := by
          intro x hx
          exact hall x (by simp [hx])
        have hrest := ih hrest htail
        omega

/--
A single-symbol split strictly increases the number of pieces
when one selected source piece splits into at least two parts.
-/
theorem splitPieces_length_gt_of_mem
    (A : FiniteDFA Q α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (symbol : α)
    (special : List (Option Q))
    (hspecial : special ∈ pieces)
    (hpieces : ∀ piece ∈ pieces, piece ≠ [])
    (hstrict :
      2 ≤ (splitBlockByTarget A special targetBlock symbol).length) :
    pieces.length <
      (pieces.flatMap
        (fun piece =>
          splitBlockByTarget A piece targetBlock symbol)).length := by
  exact flatMap_length_gt_of_mem
    pieces
    (fun piece =>
      splitBlockByTarget A piece targetBlock symbol)
    special hspecial
    (by
      intro piece hpiece
      have hn := splitBlockByTarget_nonempty
        A piece targetBlock symbol (hpieces piece hpiece)
      exact Nat.succ_le_of_lt (List.length_pos_iff.mpr hn))
    hstrict


/--
Repeated splitting over an alphabet cannot decrease the number
of pieces when all starting pieces are nonempty.
-/
theorem splitPieces_fold_length_ge
    (A : FiniteDFA Q α)
    (symbols : List α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (hpieces : ∀ piece ∈ pieces, piece ≠ []) :
    pieces.length ≤
      (symbols.foldl
        (fun currentPieces symbol =>
          currentPieces.flatMap
            (fun piece =>
              splitBlockByTarget A piece targetBlock symbol))
        pieces).length := by
  induction symbols generalizing pieces with
  | nil =>
      simp
  | cons symbol symbols ih =>
      simp only [List.foldl_cons]
      have hstep :=
        splitPieces_length_ge A pieces targetBlock symbol hpieces
      have hnext :
          ∀ piece ∈
            pieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol),
            piece ≠ [] := by
        intro piece hpiece
        exact splitPieces_preserves_nonempty
          A pieces targetBlock symbol hpieces piece hpiece
      have htail := ih
        (pieces.flatMap
          (fun piece =>
            splitBlockByTarget A piece targetBlock symbol))
        hnext
      omega


/--
A strict increase in the first alphabet split remains strict
after all remaining alphabet symbols are processed.
-/
theorem splitPieces_fold_length_gt_of_first
    (A : FiniteDFA Q α)
    (symbol : α)
    (symbols : List α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (hpieces : ∀ piece ∈ pieces, piece ≠ [])
    (hfirst :
      pieces.length <
        (pieces.flatMap
          (fun piece =>
            splitBlockByTarget A piece targetBlock symbol)).length) :
    pieces.length <
      ((symbol :: symbols).foldl
        (fun currentPieces symbol =>
          currentPieces.flatMap
            (fun piece =>
              splitBlockByTarget A piece targetBlock symbol))
        pieces).length := by
  simp only [List.foldl_cons]
  have hnext :
      ∀ piece ∈
        pieces.flatMap
          (fun piece =>
            splitBlockByTarget A piece targetBlock symbol),
        piece ≠ [] := by
    intro piece hpiece
    exact splitPieces_preserves_nonempty
      A pieces targetBlock symbol hpieces piece hpiece
  have htail :=
    splitPieces_fold_length_ge
      A symbols
      (pieces.flatMap
        (fun piece =>
          splitBlockByTarget A piece targetBlock symbol))
      targetBlock hnext
  omega


/--
Repeatedly splitting every piece over an alphabet preserves
the collection's overall state coverage.
-/
theorem splitPieces_fold_coverage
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

/--
Repeated splitting over an alphabet preserves nonemptiness
of every resulting piece.
-/
theorem splitPieces_fold_preserves_nonempty
    (A : FiniteDFA Q α)
    (symbols : List α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (hpieces : ∀ piece ∈ pieces, piece ≠ [])
    (part : List (Option Q))
    (hpart : part ∈
      symbols.foldl
        (fun currentPieces symbol =>
          currentPieces.flatMap
            (fun piece =>
              splitBlockByTarget A piece targetBlock symbol))
        pieces) :
    part ≠ [] := by
  induction symbols generalizing pieces with
  | nil =>
      simpa using hpieces part hpart
  | cons symbol symbols ih =>
      simp only [List.foldl_cons] at hpart
      apply ih
      · intro piece hpiece
        exact splitPieces_preserves_nonempty
          A pieces targetBlock symbol hpieces piece hpiece
      · exact hpart

/--
A strict split at an arbitrary alphabet position remains strict
after all later symbols are processed.
-/
theorem splitPieces_fold_length_gt_of_position
    (A : FiniteDFA Q α)
    (priorSymbols : List α)
    (symbol : α)
    (suffix : List α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (hpieces : ∀ piece ∈ pieces, piece ≠ [])
    (hsplit :
      let before :=
        priorSymbols.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          pieces
      before.length <
        (before.flatMap
          (fun piece =>
            splitBlockByTarget A piece targetBlock symbol)).length) :
    pieces.length <
      ((priorSymbols ++ [symbol] ++ suffix).foldl
        (fun currentPieces symbol =>
          currentPieces.flatMap
            (fun piece =>
              splitBlockByTarget A piece targetBlock symbol))
        pieces).length := by
  let step := fun (currentPieces : List (List (Option Q)))
      (a : α) =>
    currentPieces.flatMap
      (fun piece => splitBlockByTarget A piece targetBlock a)
  let before := priorSymbols.foldl step pieces
  have hbeforeNonempty :
      ∀ piece ∈ before, piece ≠ [] := by
    exact splitPieces_fold_preserves_nonempty
      A priorSymbols pieces targetBlock hpieces
  have hprefix :
      pieces.length ≤ before.length := by
    exact splitPieces_fold_length_ge
      A priorSymbols pieces targetBlock hpieces
  have hafter :
      before.length < (step before symbol).length := by
    simpa [before, step] using hsplit
  have hafterNonempty :
      ∀ piece ∈ step before symbol, piece ≠ [] := by
    intro piece hpiece
    exact splitPieces_preserves_nonempty
      A before targetBlock symbol hbeforeNonempty piece hpiece
  have hsuffix :=
    splitPieces_fold_length_ge
      A suffix (step before symbol) targetBlock hafterNonempty
  have hcombined :
      pieces.length <
        (suffix.foldl step (step before symbol)).length := by
    calc
      pieces.length ≤ before.length := hprefix
      _ < (step before symbol).length := hafter
      _ ≤ (suffix.foldl step (step before symbol)).length := hsuffix
  simpa [before, step, List.foldl_append,
    List.foldl_cons, List.foldl_nil] using hcombined


/--
Repeated refinement against target blocks cannot decrease the
number of pieces when all starting pieces are nonempty.
-/
theorem splitTargets_fold_length_ge
    (A : FiniteDFA Q α)
    (targets : List (List (Option Q)))
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (hpieces : ∀ piece ∈ pieces, piece ≠ []) :
    pieces.length ≤
      (targets.foldl
        (fun currentPieces targetBlock =>
          alphabet.foldl
            (fun currentPieces symbol =>
              currentPieces.flatMap
                (fun piece =>
                  splitBlockByTarget A piece targetBlock symbol))
            currentPieces)
        pieces).length := by
  induction targets generalizing pieces with
  | nil =>
      simp
  | cons targetBlock targets ih =>
      simp only [List.foldl_cons]
      let nextPieces :=
        alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          pieces
      have hstep :=
        splitPieces_fold_length_ge
          A alphabet pieces targetBlock hpieces
      have hnext :
          ∀ piece ∈ nextPieces, piece ≠ [] := by
        intro piece hpiece
        exact splitPieces_fold_preserves_nonempty
          A alphabet pieces targetBlock hpieces piece hpiece
      have htail := ih nextPieces hnext
      calc
        pieces.length ≤ nextPieces.length := hstep
        _ ≤
          (targets.foldl
            (fun currentPieces targetBlock =>
              alphabet.foldl
                (fun currentPieces symbol =>
                  currentPieces.flatMap
                    (fun piece =>
                      splitBlockByTarget A piece targetBlock symbol))
                currentPieces)
            nextPieces).length := by
              simpa [nextPieces] using htail


/--
A strict increase while processing the first target block
remains strict after all remaining target blocks are processed.
-/
theorem splitTargets_fold_length_gt_of_first
    (A : FiniteDFA Q α)
    (targetBlock : List (Option Q))
    (targets : List (List (Option Q)))
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (hpieces : ∀ piece ∈ pieces, piece ≠ [])
    (hfirst :
      pieces.length <
        (alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          pieces).length) :
    pieces.length <
      ((targetBlock :: targets).foldl
        (fun currentPieces targetBlock =>
          alphabet.foldl
            (fun currentPieces symbol =>
              currentPieces.flatMap
                (fun piece =>
                  splitBlockByTarget A piece targetBlock symbol))
            currentPieces)
        pieces).length := by
  simp only [List.foldl_cons]
  let nextPieces :=
    alphabet.foldl
      (fun currentPieces symbol =>
        currentPieces.flatMap
          (fun piece =>
            splitBlockByTarget A piece targetBlock symbol))
      pieces
  have hnext :
      ∀ piece ∈ nextPieces, piece ≠ [] := by
    intro piece hpiece
    exact splitPieces_fold_preserves_nonempty
      A alphabet pieces targetBlock hpieces piece hpiece
  have htail :=
    splitTargets_fold_length_ge
      A targets alphabet nextPieces hnext
  calc
    pieces.length < nextPieces.length := by
      simpa [nextPieces] using hfirst
    _ ≤
      (targets.foldl
        (fun currentPieces targetBlock =>
          alphabet.foldl
            (fun currentPieces symbol =>
              currentPieces.flatMap
                (fun piece =>
                  splitBlockByTarget A piece targetBlock symbol))
            currentPieces)
        nextPieces).length := htail


/--
A strict increase at an arbitrary target-block position
remains strict after all later target blocks are processed.
-/
theorem splitTargets_fold_length_gt_of_position
    (A : FiniteDFA Q α)
    (priorTargets : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (suffix : List (List (Option Q)))
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (hpieces : ∀ piece ∈ pieces, piece ≠ [])
    (hsplit :
      let before :=
        priorTargets.foldl
          (fun currentPieces target =>
            alphabet.foldl
              (fun currentPieces symbol =>
                currentPieces.flatMap
                  (fun piece =>
                    splitBlockByTarget A piece target symbol))
              currentPieces)
          pieces
      before.length <
        (alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          before).length) :
    pieces.length <
      ((priorTargets ++ [targetBlock] ++ suffix).foldl
        (fun currentPieces target =>
          alphabet.foldl
            (fun currentPieces symbol =>
              currentPieces.flatMap
                (fun piece =>
                  splitBlockByTarget A piece target symbol))
            currentPieces)
        pieces).length := by
  let step := fun (currentPieces : List (List (Option Q)))
      (target : List (Option Q)) =>
    alphabet.foldl
      (fun currentPieces symbol =>
        currentPieces.flatMap
          (fun piece =>
            splitBlockByTarget A piece target symbol))
      currentPieces
  let before := priorTargets.foldl step pieces

  have preserveTargets :
      ∀ (targets : List (List (Option Q)))
        (current : List (List (Option Q))),
        (∀ piece ∈ current, piece ≠ []) →
        ∀ part ∈
          targets.foldl
            (fun currentPieces target =>
              alphabet.foldl
                (fun currentPieces symbol =>
                  currentPieces.flatMap
                    (fun piece =>
                      splitBlockByTarget A piece target symbol))
                currentPieces)
            current,
        part ≠ [] := by
    intro targets
    induction targets with
    | nil =>
        intro current hcurrent part hpart
        simpa using hcurrent part hpart
    | cons target targets ih =>
        intro current hcurrent part hpart
        simp only [List.foldl_cons] at hpart
        apply ih
        · intro piece hp
          exact splitPieces_fold_preserves_nonempty
            A alphabet current target hcurrent piece hp
        · exact hpart

  have hbeforeNonempty :
      ∀ piece ∈ before, piece ≠ [] := by
    exact preserveTargets priorTargets pieces hpieces

  have hprefix :
      pieces.length ≤ before.length := by
    exact splitTargets_fold_length_ge
      A priorTargets alphabet pieces hpieces

  have hafter :
      before.length < (step before targetBlock).length := by
    simpa [before, step] using hsplit

  have hafterNonempty :
      ∀ piece ∈ step before targetBlock, piece ≠ [] := by
    intro piece hpiece
    exact preserveTargets [targetBlock] before hbeforeNonempty
      piece (by simpa [step] using hpiece)

  have hsuffix :=
    splitTargets_fold_length_ge
      A suffix alphabet (step before targetBlock) hafterNonempty

  have hsuffix' :
      (step before targetBlock).length ≤
        (suffix.foldl step (step before targetBlock)).length := by
    simpa [step] using hsuffix

  have hcombined :
      pieces.length <
        (suffix.foldl step (step before targetBlock)).length := by
    calc
      pieces.length ≤ before.length := hprefix
      _ < (step before targetBlock).length := hafter
      _ ≤ (suffix.foldl step (step before targetBlock)).length := hsuffix'

  simpa [before, step, List.foldl_append,
    List.foldl_cons, List.foldl_nil] using hcombined

/--
Repeated splitting over an alphabet preserves outer-list Nodup.
-/
theorem splitPieces_fold_preserves_nodup
    (A : FiniteDFA Q α)
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (hnodup : pieces.Nodup)
    (hdisjoint : BlocksPairwiseDisjoint pieces)
    (hpieces : ∀ piece ∈ pieces, piece ≠ []) :
    (alphabet.foldl
      (fun currentPieces symbol =>
        currentPieces.flatMap
          (fun piece =>
            splitBlockByTarget A piece targetBlock symbol))
      pieces).Nodup := by
  induction alphabet generalizing pieces with
  | nil =>
      simpa
  | cons symbol alphabet ih =>
      simp only [List.foldl_cons]
      have hnextNodup :=
        splitPieces_preserves_nodup
          A pieces targetBlock symbol hnodup hdisjoint hpieces
      have hnextDisjoint :=
        splitPieces_fold_preserves_pairwise_disjointness
          A [symbol] pieces targetBlock hdisjoint
      have hnextNonempty :
          ∀ piece ∈
            pieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol),
            piece ≠ [] := by
        intro piece hpiece
        exact splitPieces_preserves_nonempty
          A pieces targetBlock symbol hpieces piece hpiece
      exact ih
        (pieces := pieces.flatMap
          (fun piece =>
            splitBlockByTarget A piece targetBlock symbol))
        hnextNodup
        (by simpa using hnextDisjoint)
        hnextNonempty

/--
Repeated refinement against target blocks preserves outer-list Nodup.
-/
theorem splitTargets_fold_preserves_nodup
    (A : FiniteDFA Q α)
    (targets : List (List (Option Q)))
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (hnodup : pieces.Nodup)
    (hdisjoint : BlocksPairwiseDisjoint pieces)
    (hpieces : ∀ piece ∈ pieces, piece ≠ []) :
    (targets.foldl
      (fun currentPieces targetBlock =>
        alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          currentPieces)
      pieces).Nodup := by
  induction targets generalizing pieces with
  | nil =>
      simpa
  | cons targetBlock targets ih =>
      simp only [List.foldl_cons]
      have hnextNodup :=
        splitPieces_fold_preserves_nodup
          A alphabet pieces targetBlock hnodup hdisjoint hpieces
      have hnextDisjoint :=
        splitPieces_fold_preserves_pairwise_disjointness
          A alphabet pieces targetBlock hdisjoint
      have hnextNonempty :
          ∀ piece ∈
            alphabet.foldl
              (fun currentPieces symbol =>
                currentPieces.flatMap
                  (fun piece =>
                    splitBlockByTarget A piece targetBlock symbol))
              pieces,
            piece ≠ [] := by
        intro piece hpiece
        exact splitPieces_fold_preserves_nonempty
          A alphabet pieces targetBlock hpieces piece hpiece
      exact ih
        (alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          pieces)
        hnextNodup hnextDisjoint hnextNonempty

/--
Repeatedly refining a collection against target blocks preserves
the collection's overall state coverage.
-/
theorem splitTargets_fold_coverage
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

/--
Repeated refinement against target blocks preserves nonemptiness
of every resulting piece.
-/
theorem splitTargets_fold_preserves_nonempty
    (A : FiniteDFA Q α)
    (targets : List (List (Option Q)))
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (hpieces : ∀ piece ∈ pieces, piece ≠ [])
    (part : List (Option Q))
    (hpart : part ∈
      targets.foldl
        (fun currentPieces targetBlock =>
          alphabet.foldl
            (fun currentPieces symbol =>
              currentPieces.flatMap
                (fun piece =>
                  splitBlockByTarget A piece targetBlock symbol))
            currentPieces)
        pieces) :
    part ≠ [] := by
  induction targets generalizing pieces with
  | nil =>
      simpa using hpieces part hpart
  | cons targetBlock targets ih =>
      simp only [List.foldl_cons] at hpart
      apply ih
      · intro piece hpiece
        exact splitPieces_fold_preserves_nonempty
          A alphabet pieces targetBlock hpieces piece hpiece
      · exact hpart

/--
Repeated refinement against target blocks preserves pairwise
disjointness.
-/
theorem splitTargets_fold_preserves_pairwise_disjointness
    (A : FiniteDFA Q α)
    (targets : List (List (Option Q)))
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (hdisjoint : BlocksPairwiseDisjoint pieces) :
    BlocksPairwiseDisjoint
      (targets.foldl
        (fun currentPieces targetBlock =>
          alphabet.foldl
            (fun currentPieces symbol =>
              currentPieces.flatMap
                (fun piece =>
                  splitBlockByTarget A piece targetBlock symbol))
            currentPieces)
        pieces) := by
  induction targets generalizing pieces with
  | nil =>
      simpa using hdisjoint
  | cons targetBlock targets ih =>
      simp only [List.foldl_cons]
      apply ih
      exact splitPieces_fold_preserves_pairwise_disjointness
        A alphabet pieces targetBlock hdisjoint

/--
Refine one source block against every target block and alphabet symbol.
Each split is applied to the pieces produced by the previous split.
-/
def refineBlock
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block : List (Option Q)) :
    List (List (Option Q)) :=
  partition.foldl
    (fun pieces targetBlock =>
      A.alphabet.foldl
        (fun currentPieces symbol =>
          currentPieces.flatMap
            (fun piece =>
              splitBlockByTarget A piece targetBlock symbol))
        pieces)
    [block]


/--
Every piece produced by a split is a sublist of its source block.
-/
theorem splitBlockByTarget_piece_sublist
    (A : FiniteDFA Q α)
    (block targetBlock : List (Option Q))
    (symbol : α)
    (part : List (Option Q))
    (hpart : part ∈ splitBlockByTarget A block targetBlock symbol) :
    part.Sublist block := by
  unfold splitBlockByTarget at hpart
  rcases List.mem_filter.mp hpart with ⟨hpart, _⟩
  simp only [List.mem_cons, List.mem_nil_iff] at hpart
  rcases hpart with hpart | hpart | hfalse
  · rw [hpart]
    exact List.filter_sublist
  · rw [hpart]
    exact List.filter_sublist
  · exact False.elim hfalse

/--
Every piece produced by repeated splitting over an alphabet
is a sublist of some original piece.
-/
theorem splitPieces_fold_sublist
    (A : FiniteDFA Q α)
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (part : List (Option Q))
    (hpart : part ∈
      alphabet.foldl
        (fun currentPieces symbol =>
          currentPieces.flatMap
            (fun piece =>
              splitBlockByTarget A piece targetBlock symbol))
        pieces) :
    ∃ original ∈ pieces, part.Sublist original := by
  induction alphabet generalizing pieces with
  | nil =>
      exact ⟨part, hpart, List.Sublist.refl _⟩
  | cons symbol alphabet ih =>
      simp only [List.foldl_cons] at hpart
      let step := fun currentPieces : List (List (Option Q)) =>
        currentPieces.flatMap
          (fun piece =>
            splitBlockByTarget A piece targetBlock symbol)
      rcases ih (pieces := step pieces) hpart with
        ⟨original, horiginal, hsub⟩
      rcases List.mem_flatMap.mp horiginal with
        ⟨source, hsource, hsplit⟩
      exact ⟨source, hsource,
        hsub.trans
          (splitBlockByTarget_piece_sublist
            A source targetBlock symbol original hsplit)⟩

/--
Every piece produced by repeated target-block refinement is
a sublist of some original piece.
-/
theorem splitTargets_fold_sublist
    (A : FiniteDFA Q α)
    (targets : List (List (Option Q)))
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (part : List (Option Q))
    (hpart : part ∈
      targets.foldl
        (fun currentPieces targetBlock =>
          alphabet.foldl
            (fun currentPieces symbol =>
              currentPieces.flatMap
                (fun piece =>
                  splitBlockByTarget A piece targetBlock symbol))
            currentPieces)
        pieces) :
    ∃ original ∈ pieces, part.Sublist original := by
  induction targets generalizing pieces with
  | nil =>
      exact ⟨part, hpart, List.Sublist.refl _⟩
  | cons targetBlock targets ih =>
      simp only [List.foldl_cons] at hpart
      let step := fun currentPieces : List (List (Option Q)) =>
        alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          currentPieces
      rcases ih (pieces := step pieces) hpart with
        ⟨original, horiginal, hsub⟩
      rcases splitPieces_fold_sublist
        A alphabet pieces targetBlock original horiginal with
        ⟨source, hsource, hprev⟩
      exact ⟨source, hsource, hsub.trans hprev⟩

/--
An element of a list can be isolated as a singleton between
a prefix and suffix.
-/
theorem list_exists_append_singleton_of_mem
    {β : Type}
    (items : List β)
    (item : β)
    (hitem : item ∈ items) :
    ∃ before after,
      items = before ++ [item] ++ after := by
  induction items with
  | nil =>
      simp at hitem
  | cons head tail ih =>
      rcases List.mem_cons.mp hitem with hhead | htail
      · subst item
        exact ⟨[], tail, by simp⟩
      · obtain ⟨before, after, hdecomp⟩ := ih htail
        refine ⟨head :: before, after, ?_⟩
        simp [hdecomp, List.append_assoc]

theorem splitPieces_fold_suffix_sublist
    (A : FiniteDFA Q α)
    (prior suffix : List α)
    (pieces : List (List (Option Q)))
    (targetBlock part : List (Option Q))
    (hpart :
      part ∈
        (prior ++ suffix).foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          pieces) :
    ∃ original ∈
      prior.foldl
        (fun currentPieces symbol =>
          currentPieces.flatMap
            (fun piece =>
              splitBlockByTarget A piece targetBlock symbol))
        pieces,
      part.Sublist original := by
  rw [List.foldl_append] at hpart
  exact splitPieces_fold_sublist
    A suffix
    (prior.foldl
      (fun currentPieces symbol =>
        currentPieces.flatMap
          (fun piece =>
            splitBlockByTarget A piece targetBlock symbol))
      pieces)
    targetBlock part hpart

/--
A piece produced after processing a suffix of target blocks is a
sublist of some piece that existed before that suffix.
-/
theorem splitTargets_fold_suffix_sublist
    (A : FiniteDFA Q α)
    (prior suffix : List (List (Option Q)))
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (part : List (Option Q))
    (hpart :
      part ∈
        (prior ++ suffix).foldl
          (fun currentPieces targetBlock =>
            alphabet.foldl
              (fun currentPieces symbol =>
                currentPieces.flatMap
                  (fun piece =>
                    splitBlockByTarget A piece targetBlock symbol))
              currentPieces)
          pieces) :
    ∃ original ∈
      prior.foldl
        (fun currentPieces targetBlock =>
          alphabet.foldl
            (fun currentPieces symbol =>
              currentPieces.flatMap
                (fun piece =>
                  splitBlockByTarget A piece targetBlock symbol))
            currentPieces)
        pieces,
      part.Sublist original := by
  rw [List.foldl_append] at hpart
  exact splitTargets_fold_sublist
    A suffix alphabet
    (prior.foldl
      (fun currentPieces targetBlock =>
        alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          currentPieces)
      pieces)
    part hpart

/--
A final piece of one source block is a sublist of an
intermediate piece immediately before a selected target-block
and alphabet-symbol test.
-/
theorem refineBlock_piece_sublist_before_test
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
    ∃ piece ∈
      symbolsBefore.foldl
        (fun currentPieces a =>
          currentPieces.flatMap
            (fun currentPiece =>
              splitBlockByTarget A currentPiece targetBlock a))
        (targetsBefore.foldl
          (fun currentPieces target =>
            A.alphabet.foldl
              (fun currentPieces a =>
                currentPieces.flatMap
                  (fun currentPiece =>
                    splitBlockByTarget A currentPiece target a))
              currentPieces)
          [block]),
      part.Sublist piece := by
  unfold refineBlock at hpart
  have houter :=
    splitTargets_fold_suffix_sublist
      A (targetsBefore ++ [targetBlock]) targetsAfter
      A.alphabet [block] part (by
        simpa [List.append_assoc] using hpart)
  obtain ⟨middle, hmiddle, hpartSub⟩ := houter
  have hmiddle' :
      middle ∈
        (symbolsBefore ++ [symbol] ++ symbolsAfter).foldl
          (fun currentPieces a =>
            currentPieces.flatMap
              (fun currentPiece =>
                splitBlockByTarget A currentPiece targetBlock a))
          (targetsBefore.foldl
            (fun currentPieces target =>
              A.alphabet.foldl
                (fun currentPieces a =>
                  currentPieces.flatMap
                    (fun currentPiece =>
                      splitBlockByTarget A currentPiece target a))
                currentPieces)
            [block]) := by
    simpa [List.foldl_append, List.foldl_cons, halphabet] using hmiddle
  obtain ⟨piece, hpiece, hmiddleSub⟩ :=
    splitPieces_fold_suffix_sublist
      A symbolsBefore ([symbol] ++ symbolsAfter)
      (targetsBefore.foldl
        (fun currentPieces target =>
          A.alphabet.foldl
            (fun currentPieces a =>
              currentPieces.flatMap
                (fun currentPiece =>
                  splitBlockByTarget A currentPiece target a))
            currentPieces)
        [block])
      targetBlock middle (by
        simpa [List.append_assoc] using hmiddle')
  exact ⟨piece, hpiece, hpartSub.trans hmiddleSub⟩

/--
Every piece produced by refining one source block is a
sublist of that source block.
-/
theorem refineBlock_piece_sublist
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block part : List (Option Q))
    (hpart : part ∈ refineBlock A partition block) :
    part.Sublist block := by
  unfold refineBlock at hpart
  rcases splitTargets_fold_sublist
    A partition A.alphabet [block] part hpart with
    ⟨original, horiginal, hsub⟩
  simp only [List.mem_singleton] at horiginal
  subst original
  exact hsub

/--
Refining a nonempty source block preserves outer-list Nodup.
-/
theorem refineBlock_preserves_nodup
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block : List (Option Q))
    (hblock : block ≠ []) :
    (refineBlock A partition block).Nodup := by
  unfold refineBlock
  apply splitTargets_fold_preserves_nodup
  · simp
  · intro piece hpiece other hother hne state hp ho
    simp only [List.mem_singleton] at hpiece hother
    exact hne (hpiece.trans hother.symm)
  · intro piece hpiece
    simp only [List.mem_singleton] at hpiece
    simpa [hpiece] using hblock

/--
Refining a nonempty source block cannot decrease the number
of pieces below one.
-/
theorem refineBlock_length_ge_one
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block : List (Option Q))
    (hblock : block ≠ []) :
    1 ≤ (refineBlock A partition block).length := by
  unfold refineBlock
  have h :=
    splitTargets_fold_length_ge
      A partition A.alphabet [block]
      (by
        intro piece hpiece
        simp only [List.mem_singleton] at hpiece
        rw [hpiece]
        exact hblock)
  simpa using h


/--
A strict increase during the first target-block pass remains
strict throughout refinement of the source block.
-/
theorem refineBlock_length_gt_of_first
    (A : FiniteDFA Q α)
    (targetBlock : List (Option Q))
    (targets : List (List (Option Q)))
    (block : List (Option Q))
    (hblock : block ≠ [])
    (hfirst :
      1 <
        (A.alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          [block]).length) :
    1 <
      (refineBlock A (targetBlock :: targets) block).length := by
  have hpieces : ∀ piece ∈ [block], piece ≠ [] := by
    intro piece hpiece
    simp only [List.mem_singleton] at hpiece
    simpa [hpiece] using hblock
  have hstrict :=
    splitTargets_fold_length_gt_of_first
      A targetBlock targets A.alphabet [block] hpieces
      (by simpa using hfirst)
  simpa [refineBlock] using hstrict


/--
A strict increase after an arbitrary target-block prefix remains
strict throughout the remaining target-block refinement.
-/
theorem refineBlock_length_gt_of_position
    (A : FiniteDFA Q α)
    (priorTargets : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (suffix : List (List (Option Q)))
    (block : List (Option Q))
    (hblock : block ≠ [])
    (hsplit :
      let before :=
        priorTargets.foldl
          (fun currentPieces target =>
            A.alphabet.foldl
              (fun currentPieces symbol =>
                currentPieces.flatMap
                  (fun piece =>
                    splitBlockByTarget A piece target symbol))
              currentPieces)
          [block]
      before.length <
        (A.alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          before).length) :
    1 <
      (refineBlock A
        (priorTargets ++ [targetBlock] ++ suffix) block).length := by
  have hpieces : ∀ piece ∈ [block], piece ≠ [] := by
    intro piece hpiece
    simp only [List.mem_singleton] at hpiece
    simpa [hpiece] using hblock
  have hstrict :=
    splitTargets_fold_length_gt_of_position
      A priorTargets targetBlock suffix A.alphabet [block]
      hpieces (by simpa using hsplit)
  simpa [refineBlock] using hstrict


/--
Refining one source block produces pairwise-disjoint pieces.
-/
theorem refineBlock_preserves_pairwise_disjointness
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block : List (Option Q)) :
    BlocksPairwiseDisjoint (refineBlock A partition block) := by
  unfold refineBlock
  apply splitTargets_fold_preserves_pairwise_disjointness
  intro piece hpiece other hother hne state hp ho
  simp only [List.mem_singleton] at hpiece
  simp only [List.mem_singleton] at hother
  exact hne (hpiece.trans hother.symm)

/--
Refining a source block preserves exactly its original state coverage.
-/
theorem refineBlock_coverage
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block : List (Option Q))
    (state : Option Q) :
    state ∈ block ↔
      (∃ part ∈ refineBlock A partition block,
        state ∈ part) := by
  unfold refineBlock
  have h :=
    splitTargets_fold_coverage
      A partition A.alphabet [block] state
  simpa using h

/--
Refining one source block produces only nonempty pieces,
provided the source block itself is nonempty.
-/
theorem refineBlock_preserves_nonempty
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block : List (Option Q))
    (hblock : block ≠ [])
    (part : List (Option Q))
    (hpart : part ∈ refineBlock A partition block) :
    part ≠ [] := by
  unfold refineBlock at hpart
  exact splitTargets_fold_preserves_nonempty
    A partition A.alphabet [block]
    (by
      intro piece hpiece
      simp only [List.mem_singleton] at hpiece
      rw [hpiece]
      exact hblock)
    part hpart

/-- Apply Moore refinement to every block in a partition. -/
def refinePartition
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q))) :
    List (List (Option Q)) :=
  partition.flatMap (refineBlock A partition)

/--
Refining a partition of nonempty blocks cannot decrease
the number of blocks.
-/
theorem refinePartition_length_ge
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (hpartition : ∀ block ∈ partition, block ≠ []) :
    partition.length ≤ (refinePartition A partition).length := by
  unfold refinePartition
  apply flatMap_length_ge
  intro block hblock
  exact refineBlock_length_ge_one
    A partition block (hpartition block hblock)


/--
If one source block produces at least two refined pieces,
the complete partition refinement strictly increases its length.
-/
theorem refinePartition_length_gt_of_block
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block : List (Option Q))
    (hpartition : ∀ item ∈ partition, item ≠ [])
    (hblock : block ∈ partition)
    (hstrict : 2 ≤ (refineBlock A partition block).length) :
    partition.length < (refinePartition A partition).length := by
  unfold refinePartition
  apply flatMap_length_gt_of_mem
    partition
    (refineBlock A partition)
    block hblock
  · intro item hitem
    exact refineBlock_length_ge_one
      A partition item (hpartition item hitem)
  · exact hstrict


/--
A strict split at an arbitrary target-block position of one source
block forces strict growth of the complete partition.
-/
theorem refinePartition_length_gt_of_position
    (A : FiniteDFA Q α)
    (priorTargets : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (suffix : List (List (Option Q)))
    (block : List (Option Q))
    (hpartition :
      ∀ item ∈ priorTargets ++ [targetBlock] ++ suffix,
        item ≠ [])
    (hblock :
      block ∈ priorTargets ++ [targetBlock] ++ suffix)
    (hblockNonempty : block ≠ [])
    (hsplit :
      let before :=
        priorTargets.foldl
          (fun currentPieces target =>
            A.alphabet.foldl
              (fun currentPieces symbol =>
                currentPieces.flatMap
                  (fun piece =>
                    splitBlockByTarget A piece target symbol))
              currentPieces)
          [block]
      before.length <
        (A.alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          before).length) :
    (priorTargets ++ [targetBlock] ++ suffix).length <
      (refinePartition A
        (priorTargets ++ [targetBlock] ++ suffix)).length := by
  have hblockStrict :
      2 ≤
        (refineBlock A
          (priorTargets ++ [targetBlock] ++ suffix) block).length := by
    have h :=
      refineBlock_length_gt_of_position
        A priorTargets targetBlock suffix block
        hblockNonempty hsplit
    omega
  exact refinePartition_length_gt_of_block
    A (priorTargets ++ [targetBlock] ++ suffix)
    block hpartition hblock hblockStrict


/--
Opposite transition destinations from two states that remain
together at a selected refinement step force strict growth of
the complete partition.
-/
theorem refinePartition_length_gt_of_transition_distinction
    (A : FiniteDFA Q α)
    (priorTargets : List (List (Option Q)))
    (targetBlock : List (Option Q))
    (suffixTargets : List (List (Option Q)))
    (block : List (Option Q))
    (priorSymbols suffixSymbols : List α)
    (symbol : α)
    (piece : List (Option Q))
    (left right : Option Q)
    (hpartition :
      ∀ item ∈ priorTargets ++ [targetBlock] ++ suffixTargets,
        item ≠ [])
    (hblock :
      block ∈ priorTargets ++ [targetBlock] ++ suffixTargets)
    (hblockNonempty : block ≠ [])
    (halphabet :
      A.alphabet = priorSymbols ++ [symbol] ++ suffixSymbols)
    (hpiece :
      piece ∈
        priorSymbols.foldl
          (fun currentPieces a =>
            currentPieces.flatMap
              (fun currentPiece =>
                splitBlockByTarget A currentPiece targetBlock a))
          (priorTargets.foldl
            (fun currentPieces target =>
              A.alphabet.foldl
                (fun currentPieces a =>
                  currentPieces.flatMap
                    (fun currentPiece =>
                      splitBlockByTarget A currentPiece target a))
                currentPieces)
            [block]))
    (hleft : left ∈ piece)
    (hright : right ∈ piece)
    (hyes : liftedTransition A left symbol ∈ targetBlock)
    (hno : liftedTransition A right symbol ∉ targetBlock) :
    (priorTargets ++ [targetBlock] ++ suffixTargets).length <
      (refinePartition A
        (priorTargets ++ [targetBlock] ++ suffixTargets)).length := by
  let symbolStep :=
    fun (currentPieces : List (List (Option Q))) (a : α) =>
      currentPieces.flatMap
        (fun currentPiece =>
          splitBlockByTarget A currentPiece targetBlock a)
  let targetStep :=
    fun (currentPieces : List (List (Option Q)))
        (target : List (Option Q)) =>
      A.alphabet.foldl
        (fun currentPieces a =>
          currentPieces.flatMap
            (fun currentPiece =>
              splitBlockByTarget A currentPiece target a))
        currentPieces
  let beforeTargets := priorTargets.foldl targetStep [block]
  let beforeSymbols := priorSymbols.foldl symbolStep beforeTargets

  have hbeforeTargetsNonempty :
      ∀ currentPiece ∈ beforeTargets, currentPiece ≠ [] := by
    intro currentPiece hcurrent
    exact splitTargets_fold_preserves_nonempty
      A priorTargets A.alphabet [block]
      (by
        intro item hitem
        simp only [List.mem_singleton] at hitem
        subst item
        exact hblockNonempty)
      currentPiece (by simpa [beforeTargets, targetStep] using hcurrent)

  have hbeforeSymbolsNonempty :
      ∀ currentPiece ∈ beforeSymbols, currentPiece ≠ [] := by
    intro currentPiece hcurrent
    exact splitPieces_fold_preserves_nonempty
      A priorSymbols beforeTargets targetBlock
      hbeforeTargetsNonempty currentPiece
      (by simpa [beforeSymbols, symbolStep] using hcurrent)

  have htwo :=
    splitBlockByTarget_length_eq_two_of_distinction
      A piece targetBlock symbol left right
      hleft hright hyes hno

  have hlocal :
      beforeSymbols.length <
        (beforeSymbols.flatMap
          (fun currentPiece =>
            splitBlockByTarget A currentPiece targetBlock symbol)).length := by
    exact splitPieces_length_gt_of_mem
      A beforeSymbols targetBlock symbol piece
      (by simpa [beforeSymbols, symbolStep] using hpiece)
      hbeforeSymbolsNonempty
      (by omega)

  have hwholeAlphabet :
      beforeTargets.length <
        (A.alphabet.foldl symbolStep beforeTargets).length := by
    have h :=
      splitPieces_fold_length_gt_of_position
        A priorSymbols symbol suffixSymbols beforeTargets
        targetBlock hbeforeTargetsNonempty
        (by simpa [beforeSymbols, symbolStep] using hlocal)
    simpa [halphabet, symbolStep,
      List.foldl_append, List.foldl_cons, List.foldl_nil] using h

  have hposition :
      let before := priorTargets.foldl targetStep [block]
      before.length <
        (A.alphabet.foldl symbolStep before).length := by
    simpa [beforeTargets, targetStep, symbolStep] using hwholeAlphabet

  exact refinePartition_length_gt_of_position
    A priorTargets targetBlock suffixTargets block
    hpartition hblock hblockNonempty hposition


/--
A strict split during the first target-block pass of one source
block forces strict growth of the complete partition.
-/
theorem refinePartition_length_gt_of_first
    (A : FiniteDFA Q α)
    (targetBlock : List (Option Q))
    (targets : List (List (Option Q)))
    (block : List (Option Q))
    (hpartition :
      ∀ item ∈ targetBlock :: targets, item ≠ [])
    (htarget : targetBlock ∈ targetBlock :: targets)
    (hblock : block ∈ targetBlock :: targets)
    (hblockNonempty : block ≠ [])
    (hfirst :
      1 <
        (A.alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun piece =>
                splitBlockByTarget A piece targetBlock symbol))
          [block]).length) :
    (targetBlock :: targets).length <
      (refinePartition A (targetBlock :: targets)).length := by
  have hblockStrict :
      2 ≤
        (refineBlock A (targetBlock :: targets) block).length := by
    have h := refineBlock_length_gt_of_first
      A targetBlock targets block hblockNonempty hfirst
    omega
  exact refinePartition_length_gt_of_block
    A (targetBlock :: targets) block
    hpartition hblock hblockStrict


/--
Flattening refined source blocks preserves Nodup when the
source blocks are nonempty and pairwise disjoint.
-/
theorem flatMap_refineBlock_preserves_nodup
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (sources : List (List (Option Q)))
    (hnodup : sources.Nodup)
    (hdisjoint : BlocksPairwiseDisjoint sources)
    (hnonempty : ∀ block ∈ sources, block ≠ []) :
    (sources.flatMap (refineBlock A partition)).Nodup := by
  induction sources with
  | nil =>
      simp
  | cons block rest ih =>
      simp only [List.nodup_cons] at hnodup
      have hrestDisjoint : BlocksPairwiseDisjoint rest := by
        intro left hleft right hright hne state hl hr
        exact hdisjoint left (by simp [hleft])
          right (by simp [hright]) hne state hl hr
      have hrestNonempty :
          ∀ item ∈ rest, item ≠ [] := by
        intro item hitem
        exact hnonempty item (by simp [hitem])
      have hblockNonempty := hnonempty block (by simp)
      have hrestNodup :=
        ih hnodup.2 hrestDisjoint hrestNonempty
      have hblockNodup :=
        refineBlock_preserves_nodup A partition block hblockNonempty
      apply (List.nodup_append).2
      refine ⟨hblockNodup, hrestNodup, ?_⟩
      intro part hpart other hother heq
      rcases List.mem_flatMap.mp hother with
        ⟨otherBlock, hotherBlock, hotherRefined⟩
      have hpartNonempty :=
        refineBlock_preserves_nonempty
          A partition block hblockNonempty part hpart
      obtain ⟨state, hstate⟩ :=
        List.exists_mem_of_ne_nil part hpartNonempty
      have hstateOther : state ∈ other := by
        simpa [heq] using hstate
      have hstateBlock :=
        (refineBlock_coverage A partition block state).mpr
          ⟨part, hpart, hstate⟩
      have hstateOtherBlock :=
        (refineBlock_coverage A partition otherBlock state).mpr
          ⟨other, hotherRefined, hstateOther⟩
      have hblocksNe : block ≠ otherBlock := by
        intro heqBlocks
        apply hnodup.1
        rw [heqBlocks]
        exact hotherBlock
      exact hdisjoint block (by simp)
        otherBlock (by simp [hotherBlock])
        hblocksNe state hstateBlock hstateOtherBlock

/--
Refining a Nodup partition of nonempty, pairwise-disjoint
blocks preserves outer-list Nodup.
-/
theorem refinePartition_preserves_nodup
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (hnodup : partition.Nodup)
    (hdisjoint : BlocksPairwiseDisjoint partition)
    (hnonempty : ∀ block ∈ partition, block ≠ []) :
    (refinePartition A partition).Nodup := by
  unfold refinePartition
  exact flatMap_refineBlock_preserves_nodup
    A partition partition hnodup hdisjoint hnonempty

/--
Refining a pairwise-disjoint partition preserves pairwise
disjointness of all resulting blocks.
-/
theorem refinePartition_preserves_pairwise_disjointness
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (hdisjoint : BlocksPairwiseDisjoint partition) :
    BlocksPairwiseDisjoint (refinePartition A partition) := by
  intro part hpart other hother hne state hp ho
  unfold refinePartition at hpart hother
  rcases List.mem_flatMap.mp hpart with
    ⟨block, hblock, hrefined⟩
  rcases List.mem_flatMap.mp hother with
    ⟨otherBlock, hotherBlock, hotherRefined⟩
  by_cases hsame : block = otherBlock
  · subst otherBlock
    have hblockDisjoint :=
      refineBlock_preserves_pairwise_disjointness
        A partition block
    exact hblockDisjoint part hrefined other hotherRefined
      hne state hp ho
  · have hpSource :=
      (refineBlock_coverage A partition block state).mpr
        ⟨part, hrefined, hp⟩
    have hoSource :=
      (refineBlock_coverage A partition otherBlock state).mpr
        ⟨other, hotherRefined, ho⟩
    exact hdisjoint block hblock otherBlock hotherBlock
      hsame state hpSource hoSource

/--
Refining a partition produces only nonempty blocks,
provided every source block is nonempty.
-/
theorem refinePartition_preserves_nonempty
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (hpartition : ∀ block ∈ partition, block ≠ [])
    (part : List (Option Q))
    (hpart : part ∈ refinePartition A partition) :
    part ≠ [] := by
  unfold refinePartition at hpart
  rcases List.mem_flatMap.mp hpart with
    ⟨block, hblock, hrefined⟩
  exact refineBlock_preserves_nonempty
    A partition block (hpartition block hblock) part hrefined

/--
Refining every block preserves the partition's overall state coverage.
-/
theorem refinePartition_coverage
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

/--
Every refined block is contained in one original partition block.
Any two states in a refined block belonged to the same original block.
-/
theorem refinePartition_block_contained
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (part : List (Option Q))
    (state other : Option Q)
    (hpart : part ∈ refinePartition A partition)
    (hstate : state ∈ part)
    (hother : other ∈ part) :
    ∃ block ∈ partition,
      state ∈ block ∧ other ∈ block := by
  rcases List.mem_flatMap.mp hpart with
    ⟨block, hblock, hrefined⟩
  have hstate' :=
    (refineBlock_coverage A partition block state).mpr
      ⟨part, hrefined, hstate⟩
  have hother' :=
    (refineBlock_coverage A partition block other).mpr
      ⟨part, hrefined, hother⟩
  exact ⟨block, hblock, hstate', hother'⟩

/--
Refinement preserves acceptance consistency when the input partition
already has acceptance-consistent blocks.
-/
theorem refinePartition_preserves_acceptance_consistency
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (hconsistent :
      ∀ block ∈ partition, ∀ state other,
        state ∈ block → other ∈ block →
          liftedAccepting A state = liftedAccepting A other)
    (part : List (Option Q))
    (state other : Option Q)
    (hpart : part ∈ refinePartition A partition)
    (hstate : state ∈ part)
    (hother : other ∈ part) :
    liftedAccepting A state = liftedAccepting A other := by
  obtain ⟨block, hblock, hstate', hother'⟩ :=
    refinePartition_block_contained A partition part state other
      hpart hstate hother
  exact hconsistent block hblock state other hstate' hother'

/--
Apply partition refinement a fixed number of rounds.
The caller chooses a bound based on the finite reachable state set.
-/
def refinePartitionFuel
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q))) :
    List (List (Option Q)) :=
  match fuel with
  | 0 => partition
  | fuel + 1 =>
      refinePartitionFuel A fuel (refinePartition A partition)

/--
The partition obtained after a bounded number of Moore-refinement
rounds, using the reachable-state count as the round bound.
-/
def refinedPartition (A : FiniteDFA Q α) :
    List (List (Option Q)) :=
  refinePartitionFuel A (reachableStates A).length
    (initialPartition A)

/-- Every piece of a refined block inherits its source block's Nodup property. -/
theorem refineBlock_preserves_inner_nodup
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block : List (Option Q))
    (hblock : block.Nodup) :
    ∀ part ∈ refineBlock A partition block, part.Nodup := by
  intro part hpart
  exact (refineBlock_piece_sublist A partition block part hpart).nodup hblock

/-- Refinement preserves Nodup inside every partition block. -/
theorem refinePartition_preserves_inner_nodup
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (hpartition : ∀ block ∈ partition, block.Nodup) :
    ∀ part ∈ refinePartition A partition, part.Nodup := by
  intro part hpart
  rcases List.mem_flatMap.mp hpart with ⟨block, hblock, hpart⟩
  exact refineBlock_preserves_inner_nodup
    A partition block (hpartition block hblock) part hpart

/-- Fuel-bounded refinement preserves Nodup inside every block. -/
theorem refinePartitionFuel_preserves_inner_nodup
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (hpartition : ∀ block ∈ partition, block.Nodup) :
    ∀ block ∈ refinePartitionFuel A fuel partition, block.Nodup := by
  induction fuel generalizing partition with
  | zero =>
      simpa [refinePartitionFuel] using hpartition
  | succ fuel ih =>
      apply ih
      intro block hblock
      exact refinePartition_preserves_inner_nodup
        A partition hpartition block hblock

/-- Check whether another refinement round leaves a partition unchanged. -/
def partitionStable (A : FiniteDFA Q α)
    (partition : List (List (Option Q))) : Bool :=
  refinePartition A partition == partition


/--
Outer-list Nodup is preserved through any number of refinement rounds,
provided the input blocks are nonempty and pairwise disjoint.
-/
theorem refinePartitionFuel_preserves_nodup
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (hnodup : partition.Nodup)
    (hdisjoint : BlocksPairwiseDisjoint partition)
    (hnonempty : ∀ block ∈ partition, block ≠ []) :
    (refinePartitionFuel A fuel partition).Nodup := by
  induction fuel generalizing partition with
  | zero =>
      simpa [refinePartitionFuel] using hnodup
  | succ fuel ih =>
      apply ih
      · exact refinePartition_preserves_nodup
          A partition hnodup hdisjoint hnonempty
      · exact refinePartition_preserves_pairwise_disjointness
          A partition hdisjoint
      · intro block hblock
        exact refinePartition_preserves_nonempty
          A partition hnonempty block hblock

/--
Every state in an initial-partition block is reachable.
-/
theorem initialPartition_block_subset_reachable
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (hblock : block ∈ initialPartition A)
    (state : Option Q)
    (hstate : state ∈ block) :
    state ∈ reachableStates A := by
  unfold initialPartition at hblock
  rcases List.mem_filter.mp hblock with ⟨hblocks, _⟩
  simp only [List.mem_cons, List.mem_singleton] at hblocks
  rcases hblocks with haccept | hreject
  · subst block
    exact (List.mem_filter.mp hstate).1
  · rcases hreject with hreject | hfalse
    · subst block
      exact (List.mem_filter.mp hstate).1
    · cases hfalse

/--
Any two states in a fuel-refined block belonged to one original block.
-/
theorem refinePartitionFuel_block_contained
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (part : List (Option Q))
    (state other : Option Q)
    (hpart : part ∈ refinePartitionFuel A fuel partition)
    (hstate : state ∈ part)
    (hother : other ∈ part) :
    ∃ block ∈ partition,
      state ∈ block ∧ other ∈ block := by
  induction fuel generalizing partition part state other with
  | zero =>
      exact ⟨part, by simpa [refinePartitionFuel] using hpart,
        hstate, hother⟩
  | succ fuel ih =>
      have hpart' :
          part ∈ refinePartitionFuel A fuel
            (refinePartition A partition) := by
        simpa [refinePartitionFuel] using hpart
      obtain ⟨block, hblock, hstate', hother'⟩ :=
        ih
          (partition := refinePartition A partition)
          (part := part)
          (state := state)
          (other := other)
          hpart' hstate hother
      exact refinePartition_block_contained
        A partition block state other hblock hstate' hother'

/--
Coverage is preserved through any number of fuel-bounded refinement rounds.
-/
theorem refinePartitionFuel_coverage
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (state : Option Q) :
    (∃ block ∈ partition, state ∈ block) ↔
      (∃ block ∈ refinePartitionFuel A fuel partition,
        state ∈ block) := by
  induction fuel generalizing partition with
  | zero =>
      simp [refinePartitionFuel]
  | succ fuel ih =>
      rw [refinePartitionFuel]
      exact (refinePartition_coverage A partition state).trans
        (ih (partition := refinePartition A partition))

/--
Acceptance consistency is preserved through any number of refinement rounds.
-/
theorem refinePartitionFuel_preserves_acceptance_consistency
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (hconsistent :
      ∀ block ∈ partition, ∀ state other,
        state ∈ block → other ∈ block →
          liftedAccepting A state = liftedAccepting A other)
    (part : List (Option Q))
    (state other : Option Q)
    (hpart : part ∈ refinePartitionFuel A fuel partition)
    (hstate : state ∈ part)
    (hother : other ∈ part) :
    liftedAccepting A state = liftedAccepting A other := by
  induction fuel generalizing partition part state other hconsistent with
  | zero =>
      exact hconsistent part
        (by simpa [refinePartitionFuel] using hpart)
        state other hstate hother
  | succ fuel ih =>
      exact ih
        (partition := refinePartition A partition)
        (hconsistent := by
          intro block hblock state other hstate hother
          exact refinePartition_preserves_acceptance_consistency
            A partition hconsistent block state other hblock hstate hother)
        (part := part)
        (state := state)
        (other := other)
        (hpart := by simpa [refinePartitionFuel] using hpart)
        (hstate := hstate)
        (hother := hother)

/--
Pairwise disjointness is preserved through any number of
refinement rounds.
-/
theorem refinePartitionFuel_preserves_pairwise_disjointness
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (hdisjoint : BlocksPairwiseDisjoint partition) :
    BlocksPairwiseDisjoint (refinePartitionFuel A fuel partition) := by
  induction fuel generalizing partition with
  | zero =>
      simpa [refinePartitionFuel] using hdisjoint
  | succ fuel ih =>
      exact ih
        (partition := refinePartition A partition)
        (hdisjoint :=
          refinePartition_preserves_pairwise_disjointness
            A partition hdisjoint)

/--
Every reachable state remains covered by the final refined partition.
-/
theorem refinedPartition_coverage
    (A : FiniteDFA Q α)
    (state : Option Q)
    (hreachable : state ∈ reachableStates A) :
    ∃ block ∈ refinedPartition A, state ∈ block := by
  unfold refinedPartition
  exact (refinePartitionFuel_coverage
    A (reachableStates A).length (initialPartition A) state).mp
      (initialPartition_coverage A state hreachable)

/--
The final fuel-bounded refinement has no duplicate blocks.
-/
theorem refinedPartition_nodup
    (A : FiniteDFA Q α) :
    (refinedPartition A).Nodup := by
  unfold refinedPartition
  exact refinePartitionFuel_preserves_nodup
    A (reachableStates A).length (initialPartition A)
    (initialPartition_nodup A)
    (initialPartition_pairwise_disjoint A)
    (initialPartition_blocks_nonempty A)

/--
The final bounded refinement is pairwise disjoint.
-/
theorem refinedPartition_pairwise_disjoint
    (A : FiniteDFA Q α) :
    BlocksPairwiseDisjoint (refinedPartition A) := by
  unfold refinedPartition
  exact refinePartitionFuel_preserves_pairwise_disjointness
    A (reachableStates A).length (initialPartition A)
    (initialPartition_pairwise_disjoint A)

/--
Every refinement round preserves nonempty partition blocks
through any number of fuel steps.
-/
theorem refinePartitionFuel_preserves_nonempty
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (hpartition : ∀ block ∈ partition, block ≠ []) :
    ∀ block ∈ refinePartitionFuel A fuel partition, block ≠ [] := by
  induction fuel generalizing partition with
  | zero =>
      simpa [refinePartitionFuel] using hpartition
  | succ fuel ih =>
      apply ih
      intro block hblock
      exact refinePartition_preserves_nonempty
        A partition hpartition block hblock

/--
Every state in a final refined block belongs to the reachable-state list.
-/
theorem refinedPartition_blocks_subset_reachable
    (A : FiniteDFA Q α)
    (part : List (Option Q))
    (hpart : part ∈ refinedPartition A)
    (state : Option Q)
    (hstate : state ∈ part) :
    state ∈ reachableStates A := by
  have hnonempty : part ≠ [] := by
    unfold refinedPartition at hpart
    exact refinePartitionFuel_preserves_nonempty
      A (reachableStates A).length (initialPartition A)
      (initialPartition_blocks_nonempty A) part hpart
  obtain ⟨representative, hrepresentative⟩ :=
    List.exists_mem_of_ne_nil part hnonempty
  obtain ⟨block, hblock, _, hstate'⟩ :=
    refinePartitionFuel_block_contained
      A (reachableStates A).length (initialPartition A)
      part representative state hpart hrepresentative hstate
  exact initialPartition_block_subset_reachable
    A block hblock state hstate'


/--
The final refined partition has no more blocks than there are
reachable states, by choosing a distinct representative from
each nonempty block.
-/
theorem refinedPartition_length_le_reachableStates_length
    (A : FiniteDFA Q α) :
    (refinedPartition A).length ≤ (reachableStates A).length := by
  let representative := fun block : List (Option Q) =>
    block.headD none

  have hnonempty :
      ∀ block, block ∈ refinedPartition A → block ≠ [] := by
    intro block hblock
    unfold refinedPartition at hblock
    exact refinePartitionFuel_preserves_nonempty
      A (reachableStates A).length (initialPartition A)
      (initialPartition_blocks_nonempty A) block hblock

  have head_mem :
      ∀ block, block ≠ [] → representative block ∈ block := by
    intro block hne
    cases block with
    | nil => contradiction
    | cons state rest =>
        simp [representative, List.headD]

  have hmap_nodup :
      ∀ blocks : List (List (Option Q)),
        blocks.Nodup →
        BlocksPairwiseDisjoint blocks →
        (∀ block ∈ blocks, block ≠ []) →
        (blocks.map representative).Nodup := by
    intro blocks
    induction blocks with
    | nil =>
        intro _ _ _
        simp
    | cons block rest ih =>
        intro hblocks hdisjoint hnonempty
        simp only [List.map_cons, List.nodup_cons]
        constructor
        · intro hmem
          rcases List.mem_map.mp hmem with
            ⟨other, hother, heq⟩

          have hblock_ne_other : block ≠ other := by
            intro hEq
            subst other
            exact (List.nodup_cons.mp hblocks).1 hother

          have hb :=
            head_mem block (hnonempty block (by simp))

          have ho :=
            head_mem other (hnonempty other (by simp [hother]))

          have hshared : representative block ∈ other := by
            rw [← heq]
            exact ho

          exact hdisjoint block (by simp) other (by simp [hother])
            hblock_ne_other (representative block) hb hshared

        · apply ih
          · exact (List.nodup_cons.mp hblocks).2
          · intro b hb c hc hne state hs1 hs2
            exact hdisjoint b (by simp [hb]) c (by simp [hc])
              hne state hs1 hs2
          · intro b hb
            exact hnonempty b (by simp [hb])

  have hnodup :
      (refinedPartition A).map representative |>.Nodup :=
    hmap_nodup
      (refinedPartition A)
      (refinedPartition_nodup A)
      (refinedPartition_pairwise_disjoint A)
      hnonempty

  have hsubset :
      (refinedPartition A).map representative ⊆
        reachableStates A := by
    intro state hstate
    rcases List.mem_map.mp hstate with
      ⟨block, hblock, heq⟩
    subst state
    exact refinedPartition_blocks_subset_reachable
      A block hblock (representative block)
      (head_mem block (hnonempty block hblock))

  have hlength :=
    List.Nodup.length_le_of_subset hnodup hsubset
  simpa using hlength


/--
Any nonempty, pairwise-disjoint partition of reachable states
has at most as many blocks as there are reachable states.
-/
theorem partition_length_le_reachableStates_length
    (A : FiniteDFA Q α)
    (blocks : List (List (Option Q)))
    (hnodup : blocks.Nodup)
    (hdisjoint : BlocksPairwiseDisjoint blocks)
    (hnonempty : ∀ block ∈ blocks, block ≠ [])
    (hsubset : ∀ block ∈ blocks, ∀ state ∈ block,
      state ∈ reachableStates A) :
    blocks.length ≤ (reachableStates A).length := by
  let representative := fun block : List (Option Q) =>
    block.headD none

  have head_mem :
      ∀ block, block ≠ [] → representative block ∈ block := by
    intro block hne
    cases block with
    | nil => contradiction
    | cons state rest =>
        simp [representative, List.headD]

  have hmap_nodup :
      ∀ items : List (List (Option Q)),
        items.Nodup →
        BlocksPairwiseDisjoint items →
        (∀ block ∈ items, block ≠ []) →
        (items.map representative).Nodup := by
    intro items
    induction items with
    | nil =>
        intro _ _ _
        simp
    | cons block rest ih =>
        intro hitems hitemsDisjoint hitemsNonempty
        simp only [List.map_cons, List.nodup_cons]
        constructor
        · intro hmem
          rcases List.mem_map.mp hmem with
            ⟨other, hother, heq⟩
          have hne : block ≠ other := by
            intro heq'
            subst other
            exact (List.nodup_cons.mp hitems).1 hother
          have hb :=
            head_mem block (hitemsNonempty block (by simp))
          have ho :=
            head_mem other (hitemsNonempty other (by simp [hother]))
          have hshared : representative block ∈ other := by
            rw [← heq]
            exact ho
          exact hitemsDisjoint block (by simp)
            other (by simp [hother]) hne
            (representative block) hb hshared
        · apply ih
          · exact (List.nodup_cons.mp hitems).2
          · intro b hb c hc hne state hs1 hs2
            exact hitemsDisjoint b (by simp [hb])
              c (by simp [hc]) hne state hs1 hs2
          · intro b hb
            exact hitemsNonempty b (by simp [hb])

  have hrepresentatives :
      (blocks.map representative).Nodup :=
    hmap_nodup blocks hnodup hdisjoint hnonempty

  have hrepresentativesSubset :
      blocks.map representative ⊆ reachableStates A := by
    intro state hstate
    rcases List.mem_map.mp hstate with
      ⟨block, hblock, heq⟩
    subst state
    exact hsubset block hblock (representative block)
      (head_mem block (hnonempty block hblock))

  have hlength :=
    List.Nodup.length_le_of_subset
      hrepresentatives hrepresentativesSubset
  simpa using hlength

/-- Every block in the final partition is duplicate-free internally. -/
theorem refinedPartition_blocks_nodup
    (A : FiniteDFA Q α) :
    ∀ block ∈ refinedPartition A, block.Nodup := by
  unfold refinedPartition
  exact refinePartitionFuel_preserves_inner_nodup
    A (reachableStates A).length (initialPartition A)
    (initialPartition_blocks_nodup A)

/--
A nonempty source block whose refinement has length one
is unchanged by refinement.
-/
theorem refineBlock_eq_singleton_of_length_eq_one
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (block : List (Option Q))
    (hblock : block ≠ [])
    (hblockNodup : block.Nodup)
    (hlen : (refineBlock A partition block).length = 1) :
    refineBlock A partition block = [block] := by
  cases hparts : refineBlock A partition block with
  | nil =>
      simp [hparts] at hlen
  | cons part rest =>
      have hrest : rest = [] := by
        have hlen' : (part :: rest).length = 1 := by
          simpa [hparts] using hlen
        cases rest <;> simp_all

      subst rest

      have hsub : part.Sublist block :=
        refineBlock_piece_sublist A partition block part
          (by simp [hparts])

      have hpartNodup : part.Nodup :=
        hsub.nodup hblockNodup

      have hpartSubset : part ⊆ block :=
        hsub.subset

      have hblockSubset : block ⊆ part := by
        intro state hstate
        obtain ⟨piece, hpiece, hmem⟩ :=
          (refineBlock_coverage A partition block state).mp hstate
        have hp : piece = part := by
          simpa [hparts] using hpiece
        simpa [hp] using hmem

      have hle1 :=
        List.Nodup.length_le_of_subset hpartNodup hpartSubset
      have hle2 :=
        List.Nodup.length_le_of_subset hblockNodup hblockSubset
      have hlenparts : part.length = block.length := by
        omega

      have hpart : part = block :=
        List.Sublist.eq_of_length hsub hlenparts

      simp [hparts, hpart]

/--
If a partition is not stable, refinement strictly increases
its number of blocks, provided all source blocks are nonempty
and duplicate-free.
-/
theorem partitionStable_false_implies_length_gt
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (hpartition : ∀ block ∈ partition, block ≠ [])
    (hpartitionNodup : ∀ block ∈ partition, block.Nodup)
    (hstable : partitionStable A partition = false) :
    partition.length < (refinePartition A partition).length := by
  by_cases hle :
      (refinePartition A partition).length ≤ partition.length
  · have hall :
        ∀ block ∈ partition,
          (refineBlock A partition block).length = 1 := by
      intro block hblock
      have hge :=
        refineBlock_length_ge_one
          A partition block (hpartition block hblock)
      have hnotstrict :
          ¬ 2 ≤ (refineBlock A partition block).length := by
        intro hstrict
        have hgrowth :=
          refinePartition_length_gt_of_block
            A partition block hpartition hblock hstrict
        omega
      omega

    have hflat :
        ∀ blocks : List (List (Option Q)),
          (∀ block ∈ blocks, block ∈ partition) →
          (∀ block ∈ blocks, block.Nodup) →
          (∀ block ∈ blocks,
            (refineBlock A partition block).length = 1) →
          blocks.flatMap (refineBlock A partition) = blocks := by
      intro blocks
      induction blocks with
      | nil =>
          intro _ _ _
          rfl
      | cons block rest ih =>
          intro hsource hnodups hlengths
          have hblockSource : block ∈ partition := hsource block (by simp)
          have htailSource :
              ∀ item ∈ rest, item ∈ partition := by
            intro item hitem
            exact hsource item (by simp [hitem])
          have hheadNodup := hnodups block (by simp)
          have htailNodup :
              ∀ item ∈ rest, item.Nodup := by
            intro item hitem
            exact hnodups item (by simp [hitem])
          have hhead := hlengths block (by simp)
          have htail :
              ∀ item ∈ rest,
                (refineBlock A partition item).length = 1 := by
            intro item hitem
            exact hlengths item (by simp [hitem])
          have hsingle :=
            refineBlock_eq_singleton_of_length_eq_one
              A partition block (hpartition block hblockSource)
              hheadNodup hhead
          simp only [List.flatMap_cons]
          rw [hsingle, ih htailSource htailNodup htail]
          rfl

    have heq : refinePartition A partition = partition := by
      unfold refinePartition
      exact hflat partition (by intro block hblock; exact hblock)
        hpartitionNodup hall

    simp [partitionStable, heq] at hstable
  · omega

/--
Repeated refinement cannot decrease the number of blocks
when all starting blocks are nonempty.
-/
theorem refinePartitionFuel_length_ge
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (hpartition : ∀ block ∈ partition, block ≠ []) :
    partition.length ≤
      (refinePartitionFuel A fuel partition).length := by
  induction fuel generalizing partition with
  | zero =>
      simp [refinePartitionFuel]
  | succ fuel ih =>
      have hnext :
          ∀ block ∈ refinePartition A partition, block ≠ [] := by
        intro block hblock
        exact refinePartition_preserves_nonempty
          A partition hpartition block hblock
      have hstep :=
        refinePartition_length_ge A partition hpartition
      have htail :=
        ih (partition := refinePartition A partition) hnext
      calc
        partition.length ≤ (refinePartition A partition).length :=
          hstep
        _ ≤ (refinePartitionFuel A fuel
          (refinePartition A partition)).length := htail


/--
Once a partition is stable, any number of further refinement
rounds leave it unchanged.
-/
theorem refinePartitionFuel_eq_of_stable
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (hstable : partitionStable A partition = true) :
    refinePartitionFuel A fuel partition = partition := by
  have hfixed : refinePartition A partition = partition := by
    unfold partitionStable at hstable
    exact LawfulBEq.eq_of_beq hstable
  induction fuel with
  | zero =>
      rfl
  | succ fuel ih =>
      simp only [refinePartitionFuel, hfixed]
      exact ih

/--
If the partition after `fuel` rounds is still unstable, every
round must have strictly increased the number of blocks. Thus the
final block count is at least the initial count plus `fuel`.
-/
theorem refinePartitionFuel_length_growth_of_unstable_final
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q)))
    (hnonempty : ∀ block ∈ partition, block ≠ [])
    (hinner : ∀ block ∈ partition, block.Nodup)
    (hfinal :
      partitionStable A (refinePartitionFuel A fuel partition) = false) :
    partition.length + fuel ≤
      (refinePartitionFuel A fuel partition).length := by
  induction fuel generalizing partition with
  | zero =>
      simp [refinePartitionFuel]
  | succ fuel ih =>
      have hnextNonempty :
          ∀ block ∈ refinePartition A partition, block ≠ [] := by
        intro block hblock
        exact refinePartition_preserves_nonempty
          A partition hnonempty block hblock

      have hnextInner :
          ∀ block ∈ refinePartition A partition, block.Nodup := by
        intro block hblock
        exact refinePartition_preserves_inner_nodup
          A partition hinner block hblock

      have hstart : partitionStable A partition = false := by
        cases hstable : partitionStable A partition with
        | false =>
            rfl
        | true =>
            have hfixed :=
              refinePartitionFuel_eq_of_stable
                A (fuel + 1) partition hstable
            rw [hfixed] at hfinal
            simp [hstable] at hfinal

      have hstep :=
        partitionStable_false_implies_length_gt
          A partition hnonempty hinner hstart

      change
        partitionStable A
          (refinePartitionFuel A fuel (refinePartition A partition)) =
          false at hfinal

      have htail :
          (refinePartition A partition).length + fuel ≤
            (refinePartitionFuel A fuel
              (refinePartition A partition)).length := by
        apply ih
        · exact hnextNonempty
        · exact hnextInner
        · exact hfinal

      calc
        partition.length + (fuel + 1) ≤
            (refinePartition A partition).length + fuel := by
          omega
        _ ≤
            (refinePartitionFuel A fuel
              (refinePartition A partition)).length := htail

/--
The bounded Moore refinement is stable after a number of rounds
equal to the number of reachable lifted states.
-/
theorem refinedPartition_stable
    (A : FiniteDFA Q α)
    (hwf : WellFormed A) :
    partitionStable A (refinedPartition A) = true := by
  cases hstable : partitionStable A (refinedPartition A) with
  | true =>
      rfl
  | false =>
      have hinitialNonempty :
          initialPartition A ≠ [] :=
        initialPartition_nonempty A hwf

      have hinitialPositive :
          1 ≤ (initialPartition A).length := by
        cases hinitial : initialPartition A with
        | nil =>
            exact False.elim (hinitialNonempty hinitial)
        | cons block rest =>
            simp

      have hinitialInner :
          ∀ block ∈ initialPartition A, block.Nodup := by
        intro block hblock
        exact initialPartition_blocks_nodup A block hblock

      have hgrowth :=
        refinePartitionFuel_length_growth_of_unstable_final
          A (reachableStates A).length (initialPartition A)
          (initialPartition_blocks_nonempty A)
          hinitialInner
          (by simpa [refinedPartition] using hstable)

      have hbound :=
        refinedPartition_length_le_reachableStates_length A

      change
        (initialPartition A).length + (reachableStates A).length ≤
          (refinePartitionFuel A (reachableStates A).length
            (initialPartition A)).length at hgrowth

      change
        (refinePartitionFuel A (reachableStates A).length
          (initialPartition A)).length ≤
            (reachableStates A).length at hbound

      omega

/-- A declared-symbol successor of an enumerated reachable state is
also present in the bounded reachable-state enumeration. -/
theorem reachableStates_contains_successor
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    {state next : Option Q}
    {symbol : α}
    (hstate : state ∈ reachableStates A)
    (hsymbol : symbol ∈ A.alphabet)
    (hnext : liftedTransition A state symbol = next) :
    next ∈ reachableStates A := by
  apply reachable_mem_reachableStates A hwf
  exact Reachable.step
    (reachableStates_mem_reachable A hstate) hsymbol hnext

def liftedRun (A : FiniteDFA Q α) (word : List α) : Option Q :=
  word.foldl (fun current symbol =>
    liftedTransition A current symbol) (some A.initial)

/-- Acceptance using the implicit-sink semantics. -/
def accepts (A : FiniteDFA Q α) (word : List α) : Bool :=
  liftedAccepting A (liftedRun A word)

/--
Running a word over declared alphabet symbols from the initial
state always produces a reachable lifted state.
-/
theorem liftedRun_reachable
    (A : FiniteDFA Q α)
    (word : List α)
    (hword : ∀ symbol ∈ word, symbol ∈ A.alphabet) :
    Reachable A (liftedRun A word) := by
  unfold liftedRun
  generalize hstart : (some A.initial) = current
  have hreachable : Reachable A current := by
    rw [← hstart]
    exact Reachable.initial
  clear hstart
  induction word generalizing current with
  | nil =>
      simpa using hreachable
  | cons symbol rest ih =>
      have hsymbol : symbol ∈ A.alphabet :=
        hword symbol (by simp)
      have hrest : ∀ item ∈ rest, item ∈ A.alphabet := by
        intro item hitem
        exact hword item (by simp [hitem])
      simp only [List.foldl_cons]
      apply ih hrest
      · exact Reachable.step hreachable hsymbol rfl

theorem sink_transition_is_sink
    (A : FiniteDFA Q α) (symbol : α) :
    liftedTransition A none symbol = none := rfl

theorem sink_is_rejecting (A : FiniteDFA Q α) :
    liftedAccepting A none = false := rfl


/--
Find the unique partition block containing a given state.
The partition need not cover the entire ambient state type.
-/
def findBlock? {β : Type} [DecidableEq β] :
    List (List β) → β → Option (List β)
  | [], _ => none
  | block :: blocks, state =>
      if state ∈ block then some block
      else findBlock? blocks state

/--
A successful block lookup returns a block in the partition
that contains the requested state.
-/
theorem findBlock?_some
    {β : Type} [DecidableEq β]
    (partition : List (List β))
    (state : β)
    (block : List β)
    (hfind : findBlock? partition state = some block) :
    block ∈ partition ∧ state ∈ block := by
  induction partition with
  | nil =>
      simp [findBlock?] at hfind
  | cons head tail ih =>
      by_cases hstate : state ∈ head
      · simp only [findBlock?, if_pos hstate] at hfind
        cases hfind
        exact ⟨by simp, hstate⟩
      · have htail :
            findBlock? tail state = some block := by
          simpa [findBlock?, hstate] using hfind
        obtain ⟨hblock, hmember⟩ := ih htail
        exact ⟨by simp [hblock], hmember⟩

/--
A state covered by a partition has a successful block lookup.
-/
theorem findBlock?_exists_of_covered
    {β : Type} [DecidableEq β]
    (partition : List (List β))
    (state : β)
    (hcovered : ∃ block ∈ partition, state ∈ block) :
    ∃ block, findBlock? partition state = some block := by
  induction partition with
  | nil =>
      rcases hcovered with ⟨block, hblock, _⟩
      simp at hblock
  | cons head tail ih =>
      by_cases hstate : state ∈ head
      · exact ⟨head, by simp [findBlock?, hstate]⟩
      · have htail : ∃ block ∈ tail, state ∈ block := by
          rcases hcovered with ⟨block, hblock, hmem⟩
          rcases List.mem_cons.mp hblock with heq | htail
          · subst block
            exact False.elim (hstate hmem)
          · exact ⟨block, htail, hmem⟩
        obtain ⟨block, hfind⟩ := ih htail
        exact ⟨block, by simpa [findBlock?, hstate] using hfind⟩

theorem refinedPartition_transition_same_block
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (part dest₁ dest₂ : List (Option Q))
    (symbol : α)
    (state₁ state₂ : Option Q)
    (hpart : part ∈ refinedPartition A)
    (hmem₁ : state₁ ∈ part)
    (hmem₂ : state₂ ∈ part)
    (hsym : symbol ∈ A.alphabet)
    (hdest₁ : dest₁ ∈ refinedPartition A)
    (hdest₁_mem : liftedTransition A state₁ symbol ∈ dest₁)
    (hdest₂ : dest₂ ∈ refinedPartition A)
    (hdest₂_mem : liftedTransition A state₂ symbol ∈ dest₂) :
    dest₁ = dest₂ := by
  apply Classical.byContradiction
  intro hne

  have hstableBool :=
    refinedPartition_stable A hwf

  have hstable :
      refinePartition A (refinedPartition A) =
        refinedPartition A := by
    have hbeq :
        refinePartition A (refinedPartition A) ==
          refinedPartition A := by
      simpa [partitionStable] using hstableBool
    exact LawfulBEq.eq_of_beq hbeq

  have hnot :
      liftedTransition A state₂ symbol ∉ dest₁ := by
    intro hright
    exact refinedPartition_pairwise_disjoint
      A dest₁ hdest₁ dest₂ hdest₂ hne
      (liftedTransition A state₂ symbol)
      hright hdest₂_mem

  obtain ⟨targetsBefore, targetsAfter, htargets⟩ :=
    list_exists_append_singleton_of_mem
      (refinedPartition A) dest₁ hdest₁

  obtain ⟨symbolsBefore, symbolsAfter, halphabet⟩ :=
    list_exists_append_singleton_of_mem
      A.alphabet symbol hsym

  have hpart' :
      part ∈ refinePartition A (refinedPartition A) := by
    rw [hstable]
    exact hpart

  obtain ⟨source, hsource, hpartSource⟩ :=
    List.mem_flatMap.mp hpart'

  rw [htargets] at hsource hpartSource

  have hsourceFinal : source ∈ refinedPartition A := by
    rw [htargets]
    exact hsource

  have hsourceNonempty : source ≠ [] := by
    unfold refinedPartition at hsourceFinal
    exact refinePartitionFuel_preserves_nonempty
      A (reachableStates A).length (initialPartition A)
      (initialPartition_blocks_nonempty A) source hsourceFinal

  have hpartitionNonempty :
      ∀ item ∈
        targetsBefore ++ [dest₁] ++ targetsAfter,
        item ≠ [] := by
    intro item hitem
    have hitem' : item ∈ refinedPartition A := by
      rw [htargets]
      exact hitem
    unfold refinedPartition at hitem'
    exact refinePartitionFuel_preserves_nonempty
      A (reachableStates A).length (initialPartition A)
      (initialPartition_blocks_nonempty A) item hitem'

  obtain ⟨piece, hpiece, hpieceSub⟩ :=
    refineBlock_piece_sublist_before_test
      A targetsBefore dest₁ targetsAfter source part
      symbolsBefore symbolsAfter symbol halphabet hpartSource

  have hleft : state₁ ∈ piece :=
    hpieceSub.subset hmem₁

  have hright : state₂ ∈ piece :=
    hpieceSub.subset hmem₂

  have hgrowth :=
    refinePartition_length_gt_of_transition_distinction
      A targetsBefore dest₁ targetsAfter source
      symbolsBefore symbolsAfter symbol piece state₁ state₂
      hpartitionNonempty hsource hsourceNonempty halphabet
      hpiece hleft hright hdest₁_mem hnot

  rw [← htargets] at hgrowth
  rw [hstable] at hgrowth
  omega


/--
All states in a final refined block agree on acceptance.
-/
theorem refinedPartition_acceptance_consistent
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (state other : Option Q)
    (hblock : block ∈ refinedPartition A)
    (hstate : state ∈ block)
    (hother : other ∈ block) :
    liftedAccepting A state = liftedAccepting A other := by
  unfold refinedPartition at hblock
  exact refinePartitionFuel_preserves_acceptance_consistency
    A (reachableStates A).length (initialPartition A)
    (by
      intro part hpart state other hstate hother
      exact initialPartition_acceptance_consistent
        A part state other hpart hstate hother)
    block state other hblock hstate hother

/--
Every final refined block has a representative given by its head.
-/
theorem refinedPartition_head_mem
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (hblock : block ∈ refinedPartition A) :
    ∃ representative,
      block.head? = some representative ∧ representative ∈ block := by
  have hnonempty : block ≠ [] := by
    unfold refinedPartition at hblock
    exact refinePartitionFuel_preserves_nonempty
      A (reachableStates A).length (initialPartition A)
      (initialPartition_blocks_nonempty A) block hblock
  cases block with
  | nil =>
      exact False.elim (hnonempty rfl)
  | cons head tail =>
      exact ⟨head, rfl, by simp⟩

/-- The block containing the original initial state. -/
def quotientInitial (A : FiniteDFA Q α) :
    List (Option Q) :=
  (findBlock? (refinedPartition A) (some A.initial)).getD []

/--
Choose the first state of a quotient block as its transition
representative. Final partition blocks are nonempty.
-/
def quotientTransition
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (symbol : α) :
    Option (List (Option Q)) :=
  match block.head? with
  | none => none
  | some state =>
      findBlock? (refinedPartition A)
        (liftedTransition A state symbol)

/--
A quotient block is accepting when its representative is accepting.
Acceptance consistency of the final partition makes this independent
of the representative.
-/
def quotientAccepting (A : FiniteDFA Q α) :
    List (List (Option Q)) :=
  (refinedPartition A).filter
    (fun block => liftedAccepting A (block.headD none))

/--
The quotient DFA whose states are the actual blocks of the
stable, bounded Moore refinement.
-/
def quotientDFA (A : FiniteDFA Q α) :
    FiniteDFA (List (Option Q)) α where
  states := refinedPartition A
  alphabet := A.alphabet
  initial := quotientInitial A
  accepting := quotientAccepting A
  transition := quotientTransition A

/--
A quotient transition from a block is defined for every declared
symbol, and its destination contains the successor of every state
in the source block.
-/
theorem quotientTransition_corresponds
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (block : List (Option Q))
    (state : Option Q)
    (symbol : α)
    (hblock : block ∈ refinedPartition A)
    (hstate : state ∈ block)
    (hsymbol : symbol ∈ A.alphabet) :
    ∃ target,
      quotientTransition A block symbol = some target ∧
      liftedTransition A state symbol ∈ target := by
  obtain ⟨representative, hhead, hrepresentative⟩ :=
    refinedPartition_head_mem A block hblock

  have hrepReach :=
    refinedPartition_blocks_subset_reachable
      A block hblock representative hrepresentative
  have hstateReach :=
    refinedPartition_blocks_subset_reachable
      A block hblock state hstate

  have hrepNext :=
    reachableStates_contains_successor
      A hwf hrepReach hsymbol rfl
  have hstateNext :=
    reachableStates_contains_successor
      A hwf hstateReach hsymbol rfl

  obtain ⟨repDest, hrepDest, hrepDestMem⟩ :=
    refinedPartition_coverage A
      (liftedTransition A representative symbol) hrepNext
  obtain ⟨stateDest, hstateDest, hstateDestMem⟩ :=
    refinedPartition_coverage A
      (liftedTransition A state symbol) hstateNext

  obtain ⟨foundRepDest, hfindRep⟩ :=
    findBlock?_exists_of_covered
      (refinedPartition A)
      (liftedTransition A representative symbol)
      ⟨repDest, hrepDest, hrepDestMem⟩

  have hfoundRepMem :=
    findBlock?_some
      (refinedPartition A)
      (liftedTransition A representative symbol)
      foundRepDest hfindRep

  obtain ⟨foundStateDest, hfindState⟩ :=
    findBlock?_exists_of_covered
      (refinedPartition A)
      (liftedTransition A state symbol)
      ⟨stateDest, hstateDest, hstateDestMem⟩

  have hfoundStateMem :=
    findBlock?_some
      (refinedPartition A)
      (liftedTransition A state symbol)
      foundStateDest hfindState

  have hdestEq :=
    refinedPartition_transition_same_block
      A hwf block foundRepDest foundStateDest
      symbol representative state
      hblock hrepresentative hstate hsymbol
      hfoundRepMem.1 hfoundRepMem.2
      hfoundStateMem.1 hfoundStateMem.2

  refine ⟨foundRepDest, ?_, ?_⟩
  · simp [quotientTransition, hhead, hfindRep]
  · rw [hdestEq]
    exact hfoundStateMem.2

/--
A quotient lifted transition preserves block membership for
every state in the source block.
-/
theorem quotientLiftedTransition_corresponds
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (block : List (Option Q))
    (state : Option Q)
    (symbol : α)
    (hblock : block ∈ refinedPartition A)
    (hstate : state ∈ block)
    (hsymbol : symbol ∈ A.alphabet) :
    ∃ target,
      liftedTransition (quotientDFA A) (some block) symbol =
        some target ∧
      liftedTransition A state symbol ∈ target := by
  obtain ⟨target, htransition, hmembership⟩ :=
    quotientTransition_corresponds
      A hwf block state symbol hblock hstate hsymbol
  exact ⟨target, by
    simpa [liftedTransition, quotientDFA] using htransition,
    hmembership⟩


/--
The quotient initial block contains the original DFA's initial state.
-/
theorem quotientInitial_contains_initial
    (A : FiniteDFA Q α)
    (hwf : WellFormed A) :
    some A.initial ∈ quotientInitial A := by
  have hreachable :=
    reachable_mem_reachableStates A hwf Reachable.initial
  obtain ⟨block, hblock, hstate⟩ :=
    refinedPartition_coverage A (some A.initial) hreachable
  obtain ⟨initialBlock, hfind⟩ :=
    findBlock?_exists_of_covered
      (refinedPartition A) (some A.initial)
      ⟨block, hblock, hstate⟩
  have hmember :=
    (findBlock?_some
      (refinedPartition A) (some A.initial)
      initialBlock hfind).2
  simpa [quotientInitial, hfind] using hmember

/--
The quotient DFA is well formed: its initial block exists,
its accepting blocks are declared states, and every successful
quotient transition targets a declared block.
-/
theorem quotientDFA_wellFormed
    (A : FiniteDFA Q α)
    (hwf : WellFormed A) :
    WellFormed (quotientDFA A) := by
  constructor
  · have hinitial : Reachable A (some A.initial) :=
      Reachable.initial
    have hreachable :=
      reachable_mem_reachableStates A hwf hinitial
    obtain ⟨block, hblock, hstate⟩ :=
      refinedPartition_coverage A
        (some A.initial) hreachable
    obtain ⟨initialBlock, hfind⟩ :=
      findBlock?_exists_of_covered
        (refinedPartition A) (some A.initial)
        ⟨block, hblock, hstate⟩
    have hblockMem :=
      (findBlock?_some
        (refinedPartition A) (some A.initial)
        initialBlock hfind).1
    change quotientInitial A ∈ refinedPartition A
    simpa [quotientInitial, hfind] using hblockMem
  constructor
  · intro block hblock
    change block ∈ quotientAccepting A at hblock
    exact (List.mem_filter.mp hblock).1
  · intro block symbol target hblock hsymbol htransition
    change block ∈ refinedPartition A at hblock
    change symbol ∈ A.alphabet at hsymbol
    change quotientTransition A block symbol = some target
      at htransition
    unfold quotientTransition at htransition
    cases hhead : block.head? with
    | none =>
        simp [hhead] at htransition
    | some representative =>
        simp [hhead] at htransition
        exact (findBlock?_some
          (refinedPartition A)
          (liftedTransition A representative symbol)
          target htransition).1

/--
Running the same word from a quotient block and any original state
inside it produces a quotient block containing the original result.
-/
theorem quotientRun_corresponds_from
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (block : List (Option Q))
    (state : Option Q)
    (hblock : block ∈ refinedPartition A)
    (hstate : state ∈ block)
    (word : List α)
    (hword : ∀ symbol ∈ word, symbol ∈ A.alphabet) :
    ∃ target,
      List.foldl
        (fun current symbol =>
          liftedTransition (quotientDFA A) current symbol)
        (some block) word = some target ∧
      target ∈ refinedPartition A ∧
      List.foldl
        (fun current symbol =>
          liftedTransition A current symbol)
        state word ∈ target := by
  induction word generalizing block state hblock hstate with
  | nil =>
      exact ⟨block, rfl, hblock, hstate⟩
  | cons symbol rest ih =>
      have hsymbol : symbol ∈ A.alphabet :=
        hword symbol (by simp)
      have hrest : ∀ item ∈ rest, item ∈ A.alphabet := by
        intro item hitem
        exact hword item (by simp [hitem])

      obtain ⟨nextBlock, hqstep, hstep⟩ :=
        quotientLiftedTransition_corresponds
          A hwf block state symbol hblock hstate hsymbol

      have hqwf := quotientDFA_wellFormed A hwf
      have hqstep' :
          quotientTransition A block symbol = some nextBlock := by
        change quotientTransition A block symbol = some nextBlock
          at hqstep
        exact hqstep

      have hnextBlock : nextBlock ∈ refinedPartition A :=
        hqwf.2.2 block symbol nextBlock hblock hsymbol hqstep'

      obtain ⟨target, hqrun, htarget, horun⟩ :=
        ih nextBlock (liftedTransition A state symbol)
          hnextBlock hstep hrest

      refine ⟨target, ?_, htarget, horun⟩
      simpa [List.foldl_cons, hqstep] using hqrun

/--
The quotient run from its initial block always contains the
corresponding original lifted run state.
-/
theorem liftedRun_quotient_corresponds
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (word : List α)
    (hword : ∀ symbol ∈ word, symbol ∈ A.alphabet) :
    ∃ block,
      liftedRun (quotientDFA A) word = some block ∧
      block ∈ refinedPartition A ∧
      liftedRun A word ∈ block := by
  have hblock : quotientInitial A ∈ refinedPartition A :=
    (quotientDFA_wellFormed A hwf).1
  have hstate : some A.initial ∈ quotientInitial A :=
    quotientInitial_contains_initial A hwf
  obtain ⟨block, hqrun, hblock', horun⟩ :=
    quotientRun_corresponds_from
      A hwf (quotientInitial A) (some A.initial)
      hblock hstate word hword
  exact ⟨block,
    by simpa [liftedRun, quotientDFA] using hqrun,
    hblock',
    by simpa [liftedRun] using horun⟩

/--
The quotient block's accepting status agrees with every original
state contained in that block.
-/
theorem quotientAccepting_corresponds
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (state : Option Q)
    (hblock : block ∈ refinedPartition A)
    (hstate : state ∈ block) :
    liftedAccepting (quotientDFA A) (some block) =
      liftedAccepting A state := by
  obtain ⟨representative, hhead, hrepresentative⟩ :=
    refinedPartition_head_mem A block hblock

  have hconsistent :=
    refinedPartition_acceptance_consistent
      A block representative state
      hblock hrepresentative hstate

  have hquotient :
      liftedAccepting (quotientDFA A) (some block) =
        liftedAccepting A representative := by
    simp [liftedAccepting, quotientDFA, quotientAccepting,
      List.contains_iff_mem, hblock, hhead]

  exact hquotient.trans hconsistent
/--
The quotient DFA recognizes exactly the same words as the original
DFA, for words over the declared alphabet.
-/
theorem quotient_accepts_iff
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (word : List α)
    (hword : ∀ symbol ∈ word, symbol ∈ A.alphabet) :
    accepts (quotientDFA A) word = accepts A word := by
  obtain ⟨block, hquotientRun, hblock, horiginalRun⟩ :=
    liftedRun_quotient_corresponds A hwf word hword

  have haccept :=
    quotientAccepting_corresponds
      A block (liftedRun A word) hblock horiginalRun

  simpa [accepts, hquotientRun] using haccept


theorem quotient_every_block_reachable
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (block : List (Option Q))
    (hblock : block ∈ refinedPartition A) :
    Reachable (quotientDFA A) (some block) := by
  obtain ⟨representative, hhead, hrepresentative⟩ :=
    refinedPartition_head_mem A block hblock

  have hreachable : Reachable A representative :=
    reachableStates_mem_reachable A
      (refinedPartition_blocks_subset_reachable
        A block hblock representative hrepresentative)

  have hquotient :
      ∀ state, Reachable A state →
        ∃ currentBlock,
          currentBlock ∈ refinedPartition A ∧
          state ∈ currentBlock ∧
          Reachable (quotientDFA A) (some currentBlock) := by
    intro state hreach
    induction hreach with
    | initial =>
        exact ⟨quotientInitial A,
          (quotientDFA_wellFormed A hwf).1,
          quotientInitial_contains_initial A hwf,
          Reachable.initial⟩
    | @step state next symbol hprevious hsymbol htransition ih =>
        obtain ⟨currentBlock, hcurrentBlock, hstate, hcurrentReach⟩ :=
          ih
        obtain ⟨nextBlock, hquotientStep, horiginalStep⟩ :=
          quotientLiftedTransition_corresponds
            A hwf currentBlock state symbol
            hcurrentBlock hstate hsymbol

        have hnextmem : next ∈ nextBlock := by
          simpa [htransition] using horiginalStep

        have hnextBlock : nextBlock ∈ refinedPartition A :=
          (quotientDFA_wellFormed A hwf).2.2
            currentBlock symbol nextBlock
            hcurrentBlock hsymbol hquotientStep

        have hquotientTransition :
            liftedTransition (quotientDFA A)
                (some currentBlock) symbol = some nextBlock := by
          simpa [liftedTransition, quotientDFA] using hquotientStep

        exact ⟨nextBlock, hnextBlock, hnextmem,
          Reachable.step hcurrentReach hsymbol hquotientTransition⟩

  obtain ⟨otherBlock, hotherBlock, hrepOther, hotherReach⟩ :=
    hquotient representative hreachable

  have hdisjoint := refinedPartition_pairwise_disjoint A
  have heq : otherBlock = block := by
    by_cases heq : otherBlock = block
    · exact heq
    · exact False.elim
        (hdisjoint otherBlock hotherBlock block hblock
          heq representative hrepOther hrepresentative)

  simpa [heq] using hotherReach


def liftedRunFrom
    (A : FiniteDFA Q α)
    (start : Option Q)
    (word : List α) : Option Q :=
  word.foldl (fun current symbol =>
    liftedTransition A current symbol) start


theorem liftedRunFrom_cons
    (A : FiniteDFA Q α)
    (start : Option Q)
    (symbol : α)
    (word : List α) :
    liftedRunFrom A start (symbol :: word) =
      liftedRunFrom A (liftedTransition A start symbol) word := by
  rfl


theorem refinePartitionFuel_succ_right
    (A : FiniteDFA Q α)
    (fuel : Nat)
    (partition : List (List (Option Q))) :
    refinePartitionFuel A (fuel + 1) partition =
      refinePartition A (refinePartitionFuel A fuel partition) := by
  induction fuel generalizing partition with
  | zero =>
      simp [refinePartitionFuel]
  | succ fuel ih =>
      simpa [refinePartitionFuel] using
        ih (partition := refinePartition A partition)


theorem splitBlockByTarget_same_side_common_piece
    (A : FiniteDFA Q α)
    (source target : List (Option Q))
    (symbol : α)
    (left right : Option Q)
    (hleft : left ∈ source)
    (hright : right ∈ source)
    (hsame :
      (liftedTransition A left symbol ∈ target) =
      (liftedTransition A right symbol ∈ target)) :
    ∃ piece ∈ splitBlockByTarget A source target symbol,
      left ∈ piece ∧ right ∈ piece := by
  by_cases h : liftedTransition A left symbol ∈ target
  · have hr : liftedTransition A right symbol ∈ target := hsame ▸ h
    let piece := source.filter
      (fun state => target.contains (liftedTransition A state symbol))
    have hl : left ∈ piece :=
      List.mem_filter.mpr ⟨hleft, List.contains_iff_mem.mpr h⟩
    have rr : right ∈ piece :=
      List.mem_filter.mpr ⟨hright, List.contains_iff_mem.mpr hr⟩
    have hn : piece ≠ [] := by
      intro e
      simp [e] at hl
    refine ⟨piece, ?_, hl, rr⟩
    unfold splitBlockByTarget
    change piece ∈
      ([source.filter
          (fun state => target.contains (liftedTransition A state symbol)),
        source.filter
          (fun state => !(target.contains (liftedTransition A state symbol)))]
        ).filter (fun part => !part.isEmpty)
    apply List.mem_filter.mpr
    constructor
    · simp [piece]
    · simp [hn]
  · have hr : liftedTransition A right symbol ∉ target := by
      intro hr
      exact h (hsame ▸ hr)
    let piece := source.filter
      (fun state => !(target.contains (liftedTransition A state symbol)))
    have hl : left ∈ piece :=
      List.mem_filter.mpr ⟨hleft, by simp [piece, h]⟩
    have rr : right ∈ piece :=
      List.mem_filter.mpr ⟨hright, by simp [piece, hr]⟩
    have hn : piece ≠ [] := by
      intro e
      simp [e] at hl
    refine ⟨piece, ?_, hl, rr⟩
    unfold splitBlockByTarget
    change piece ∈
      ([source.filter
          (fun state => target.contains (liftedTransition A state symbol)),
        source.filter
          (fun state => !(target.contains (liftedTransition A state symbol)))]
        ).filter (fun part => !part.isEmpty)
    apply List.mem_filter.mpr
    constructor
    · simp [piece]
    · simp [hn]


theorem splitPieces_fold_same_side_common_piece
    (A : FiniteDFA Q α)
    (alphabet : List α)
    (pieces : List (List (Option Q)))
    (target : List (Option Q))
    (left right : Option Q)
    (hcovered :
      ∃ piece ∈ pieces, left ∈ piece ∧ right ∈ piece)
    (hsame :
      ∀ symbol ∈ alphabet,
        (liftedTransition A left symbol ∈ target) =
        (liftedTransition A right symbol ∈ target)) :
    ∃ piece ∈
      alphabet.foldl
        (fun currentPieces symbol =>
          currentPieces.flatMap
            (fun piece =>
              splitBlockByTarget A piece target symbol))
        pieces,
      left ∈ piece ∧ right ∈ piece := by
  induction alphabet generalizing pieces with
  | nil =>
      simpa using hcovered
  | cons symbol alphabet ih =>
      obtain ⟨source, hsource, hleft, hright⟩ := hcovered
      have hsameHead := hsame symbol (by simp)
      obtain ⟨piece, hpiece, hleftPiece, hrightPiece⟩ :=
        splitBlockByTarget_same_side_common_piece
          A source target symbol left right hleft hright hsameHead
      have hnext :
          ∃ current ∈
            pieces.flatMap
              (fun item =>
                splitBlockByTarget A item target symbol),
            left ∈ current ∧ right ∈ current := by
        exact ⟨piece, List.mem_flatMap.mpr ⟨source, hsource, hpiece⟩,
          hleftPiece, hrightPiece⟩
      apply ih (pieces :=
        pieces.flatMap
          (fun item =>
            splitBlockByTarget A item target symbol)) hnext
      intro a ha
      exact hsame a (by simp [ha])


theorem splitTargets_fold_same_side_common_piece
    (A : FiniteDFA Q α)
    (targets : List (List (Option Q)))
    (pieces : List (List (Option Q)))
    (left right : Option Q)
    (hcovered :
      ∃ piece ∈ pieces, left ∈ piece ∧ right ∈ piece)
    (hsame :
      ∀ target ∈ targets,
        ∀ symbol ∈ A.alphabet,
          (liftedTransition A left symbol ∈ target) =
          (liftedTransition A right symbol ∈ target)) :
    ∃ piece ∈
      targets.foldl
        (fun currentPieces target =>
          A.alphabet.foldl
            (fun currentPieces symbol =>
              currentPieces.flatMap
                (fun piece =>
                  splitBlockByTarget A piece target symbol))
            currentPieces)
        pieces,
      left ∈ piece ∧ right ∈ piece := by
  induction targets generalizing pieces with
  | nil =>
      simpa using hcovered
  | cons target targets ih =>
      have hsameTarget :
          ∀ symbol ∈ A.alphabet,
            (liftedTransition A left symbol ∈ target) =
            (liftedTransition A right symbol ∈ target) := by
        intro symbol hsymbol
        exact hsame target (by simp) symbol hsymbol
      obtain ⟨piece, hpiece, hleft, hright⟩ :=
        splitPieces_fold_same_side_common_piece
          A A.alphabet pieces target left right hcovered hsameTarget
      have hnext :
          ∃ current ∈
            A.alphabet.foldl
              (fun currentPieces symbol =>
                currentPieces.flatMap
                  (fun item =>
                    splitBlockByTarget A item target symbol))
              pieces,
            left ∈ current ∧ right ∈ current := by
        exact ⟨piece, hpiece, hleft, hright⟩
      apply ih (pieces :=
        A.alphabet.foldl
          (fun currentPieces symbol =>
            currentPieces.flatMap
              (fun item =>
                splitBlockByTarget A item target symbol))
          pieces) hnext
      intro next hnext symbol hsymbol
      exact hsame next (List.mem_cons_of_mem target hnext)
        symbol hsymbol


theorem refineBlock_same_side_common_piece
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (source : List (Option Q))
    (left right : Option Q)
    (hleft : left ∈ source)
    (hright : right ∈ source)
    (hsame :
      ∀ target ∈ partition,
        ∀ symbol ∈ A.alphabet,
          (liftedTransition A left symbol ∈ target) =
          (liftedTransition A right symbol ∈ target)) :
    ∃ piece ∈ refineBlock A partition source,
      left ∈ piece ∧ right ∈ piece := by
  unfold refineBlock
  exact splitTargets_fold_same_side_common_piece
    A partition [source] left right
    ⟨source, by simp, hleft, hright⟩ hsame


theorem refinePartition_same_side_common_piece
    (A : FiniteDFA Q α)
    (partition : List (List (Option Q)))
    (source : List (Option Q))
    (left right : Option Q)
    (hsource : source ∈ partition)
    (hleft : left ∈ source)
    (hright : right ∈ source)
    (hsame :
      ∀ target ∈ partition,
        ∀ symbol ∈ A.alphabet,
          (liftedTransition A left symbol ∈ target) =
          (liftedTransition A right symbol ∈ target)) :
    ∃ piece ∈ refinePartition A partition,
      left ∈ piece ∧ right ∈ piece := by
  unfold refinePartition
  obtain ⟨piece, hpiece, hleftPiece, hrightPiece⟩ :=
    refineBlock_same_side_common_piece
      A partition source left right hleft hright hsame
  exact ⟨piece,
    List.mem_flatMap.mpr ⟨source, hsource, hpiece⟩,
    hleftPiece, hrightPiece⟩




theorem language_equivalent_states_share_refinement_block
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (fuel : Nat)
    (left right : Option Q)
    (hleftReach : left ∈ reachableStates A)
    (hrightReach : right ∈ reachableStates A)
    (hequiv :
      ∀ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) →
        liftedAccepting A (liftedRunFrom A left word) =
          liftedAccepting A (liftedRunFrom A right word)) :
    ∃ block ∈ refinePartitionFuel A fuel (initialPartition A),
      left ∈ block ∧ right ∈ block := by
  induction fuel generalizing left right hleftReach hrightReach hequiv with
  | zero =>
      have hsameAccept :
          liftedAccepting A left = liftedAccepting A right := by
        simpa [liftedRunFrom] using hequiv [] (by simp)
      obtain ⟨block, hblock, hleft⟩ :=
        reachable_mem_initialPartition A left hleftReach
      have hright : right ∈ block := by
        have hblock' := hblock
        simp only [initialPartition, List.mem_filter] at hblock'
        rcases hblock' with ⟨hchoice, _⟩
        simp only [List.mem_cons, List.mem_singleton] at hchoice
        rcases hchoice with haccept | hreject | hempty
        · rw [haccept] at hleft ⊢
          have hleftAccept : liftedAccepting A left = true :=
            (List.mem_filter.mp hleft).2
          apply List.mem_filter.mpr
          exact ⟨hrightReach, by
            rw [← hsameAccept]
            exact hleftAccept⟩
        · rw [hreject] at hleft ⊢
          have hleftReject : !(liftedAccepting A left) :=
            (List.mem_filter.mp hleft).2
          apply List.mem_filter.mpr
          exact ⟨hrightReach, by
            rw [← hsameAccept]
            exact hleftReject⟩
        · exact False.elim (by simpa using hempty)
      exact ⟨block, by simpa [refinePartitionFuel] using hblock,
        hleft, hright⟩
  | succ fuel ih =>
      obtain ⟨source, hsource, hleftSource, hrightSource⟩ :=
        ih left right hleftReach hrightReach hequiv
      have hdisjoint :=
        refinePartitionFuel_preserves_pairwise_disjointness
          A fuel (initialPartition A)
          (initialPartition_pairwise_disjoint A)
      have hsameTargetMembership :
          ∀ target ∈ refinePartitionFuel A fuel (initialPartition A),
            ∀ symbol ∈ A.alphabet,
              (liftedTransition A left symbol ∈ target) =
                (liftedTransition A right symbol ∈ target) := by
        intro target htarget symbol hsymbol
        have hleftNextReach :
            liftedTransition A left symbol ∈ reachableStates A :=
          reachableStates_contains_successor
            A hwf hleftReach hsymbol rfl
        have hrightNextReach :
            liftedTransition A right symbol ∈ reachableStates A :=
          reachableStates_contains_successor
            A hwf hrightReach hsymbol rfl
        have hnextEquiv :
            ∀ word, (∀ item ∈ word, item ∈ A.alphabet) →
              liftedAccepting A
                  (liftedRunFrom A (liftedTransition A left symbol) word) =
                liftedAccepting A
                  (liftedRunFrom A (liftedTransition A right symbol) word) := by
          intro word hword
          have h := hequiv (symbol :: word) (by
            intro item hitem
            simp only [List.mem_cons] at hitem
            rcases hitem with rfl | hitem
            · exact hsymbol
            · exact hword item hitem)
          simpa only [liftedRunFrom_cons] using h
        obtain ⟨commonBlock, hcommonBlock, hleftNext, hrightNext⟩ :=
          ih (liftedTransition A left symbol) (liftedTransition A right symbol) hleftNextReach hrightNextReach hnextEquiv
        apply propext
        constructor
        · intro hleftMem
          by_cases hrightMem :
              liftedTransition A right symbol ∈ target
          · exact hrightMem
          · have hfalse : False :=
              hdisjoint target htarget commonBlock hcommonBlock
                (by
                  intro heq
                  subst target
                  exact hrightMem hrightNext)
                (liftedTransition A left symbol)
                hleftMem hleftNext
            exact False.elim hfalse
        · intro hrightMem
          by_cases hleftMem :
              liftedTransition A left symbol ∈ target
          · exact hleftMem
          · have hfalse : False :=
              hdisjoint commonBlock hcommonBlock target htarget
                (by
                  intro heq
                  subst target
                  exact hleftMem hleftNext)
                (liftedTransition A right symbol)
                hrightNext hrightMem
            exact False.elim hfalse
      obtain ⟨piece, hpiece, hleftPiece, hrightPiece⟩ :=
        refinePartition_same_side_common_piece
          A (refinePartitionFuel A fuel (initialPartition A))
          source left right hsource hleftSource hrightSource
          hsameTargetMembership
      rw [refinePartitionFuel_succ_right]
      exact ⟨piece, hpiece, hleftPiece, hrightPiece⟩


/-- States in the same final refinement block agree on every
word over the declared alphabet. -/

theorem refinedPartition_block_language_agreement
    (A : FiniteDFA Q α)
    (hwf : WellFormed A) :
    ∀ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) →
      ∀ block, block ∈ refinedPartition A →
        ∀ left right : Option Q,
          left ∈ block → right ∈ block →
          liftedAccepting A (liftedRunFrom A left word) =
            liftedAccepting A (liftedRunFrom A right word) := by
  intro word
  induction word with
  | nil =>
      intro hword block hblock left right hleft hright
      simpa [liftedRunFrom] using
        refinedPartition_acceptance_consistent
          A block left right hblock hleft hright
  | cons symbol suffix ih =>
      intro hword block hblock left right hleft hright
      have hsymbol : symbol ∈ A.alphabet :=
        hword symbol (by simp)
      have hleftReach :
          left ∈ reachableStates A :=
        refinedPartition_blocks_subset_reachable
          A block hblock left hleft
      have hrightReach :
          right ∈ reachableStates A :=
        refinedPartition_blocks_subset_reachable
          A block hblock right hright
      have hleftNextReach :
          liftedTransition A left symbol ∈ reachableStates A :=
        reachableStates_contains_successor
          A hwf hleftReach hsymbol rfl
      have hrightNextReach :
          liftedTransition A right symbol ∈ reachableStates A :=
        reachableStates_contains_successor
          A hwf hrightReach hsymbol rfl
      obtain ⟨destLeft, hdestLeft, hleftNext⟩ :=
        refinedPartition_coverage A
          (liftedTransition A left symbol) hleftNextReach
      obtain ⟨destRight, hdestRight, hrightNext⟩ :=
        refinedPartition_coverage A
          (liftedTransition A right symbol) hrightNextReach
      have hdestEq :=
        refinedPartition_transition_same_block
          A hwf block destLeft destRight symbol
          left right hblock hleft hright hsymbol
          hdestLeft hleftNext hdestRight hrightNext
      have hsuffix :
          ∀ item ∈ suffix, item ∈ A.alphabet := by
        intro item hitem
        exact hword item (by simp [hitem])
      have hrightNext' :
          liftedTransition A right symbol ∈ destLeft := by
        simpa [hdestEq] using hrightNext
      exact ih hsuffix destLeft hdestLeft
        (liftedTransition A left symbol)
        (liftedTransition A right symbol)
        hleftNext hrightNext'


/-- Any two distinct final blocks contain representatives distinguished
by an alphabet word. -/

theorem distinct_refined_blocks_have_distinguishing_word
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (leftBlock rightBlock : List (Option Q))
    (hleftBlock : leftBlock ∈ refinedPartition A)
    (hrightBlock : rightBlock ∈ refinedPartition A)
    (hne : leftBlock ≠ rightBlock) :
    ∃ leftRep rightRep,
      leftRep ∈ leftBlock ∧ rightRep ∈ rightBlock ∧
      ∃ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) ∧
        liftedAccepting A (liftedRunFrom A leftRep word) ≠
          liftedAccepting A (liftedRunFrom A rightRep word) := by
  obtain ⟨leftRep, hleftHead, hleftRep⟩ :=
    refinedPartition_head_mem A leftBlock hleftBlock
  obtain ⟨rightRep, hrightHead, hrightRep⟩ :=
    refinedPartition_head_mem A rightBlock hrightBlock

  by_cases hdist :
      ∃ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) ∧
        liftedAccepting A (liftedRunFrom A leftRep word) ≠
          liftedAccepting A (liftedRunFrom A rightRep word)
  · exact ⟨leftRep, rightRep, hleftRep, hrightRep, hdist⟩
  · have hequiv :
        ∀ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) →
          liftedAccepting A (liftedRunFrom A leftRep word) =
            liftedAccepting A (liftedRunFrom A rightRep word) := by
      intro word hword
      by_cases heq :
          liftedAccepting A (liftedRunFrom A leftRep word) =
            liftedAccepting A (liftedRunFrom A rightRep word)
      · exact heq
      · exact False.elim (hdist ⟨word, hword, heq⟩)

    obtain ⟨commonBlock, hcommonBlock, hleftCommon, hrightCommon⟩ :=
      language_equivalent_states_share_refinement_block
        A hwf (reachableStates A).length
        leftRep rightRep
        (refinedPartition_blocks_subset_reachable
          A leftBlock hleftBlock leftRep hleftRep)
        (refinedPartition_blocks_subset_reachable
          A rightBlock hrightBlock rightRep hrightRep)
        hequiv

    have hcommonFinal :
        commonBlock ∈ refinedPartition A := by
      simpa [refinedPartition] using hcommonBlock

    have hdisjoint := refinedPartition_pairwise_disjoint A

    have hleftEq : leftBlock = commonBlock := by
      by_cases heq : leftBlock = commonBlock
      · exact heq
      · exact False.elim
          (hdisjoint leftBlock hleftBlock commonBlock hcommonFinal
            heq leftRep hleftRep hleftCommon)

    have hrightEq : rightBlock = commonBlock := by
      by_cases heq : rightBlock = commonBlock
      · exact heq
      · exact False.elim
          (hdisjoint rightBlock hrightBlock commonBlock hcommonFinal
            heq rightRep hrightRep hrightCommon)

    exact False.elim (hne (hleftEq.trans hrightEq.symm))


/-- Distinct states of the quotient DFA are distinguishable by an
alphabet word. -/

theorem quotient_distinct_blocks_distinguishable
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (leftBlock rightBlock : List (Option Q))
    (hleftBlock : leftBlock ∈ refinedPartition A)
    (hrightBlock : rightBlock ∈ refinedPartition A)
    (hne : leftBlock ≠ rightBlock) :
    ∃ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) ∧
      liftedAccepting (quotientDFA A)
        (List.foldl
          (fun current symbol =>
            liftedTransition (quotientDFA A) current symbol)
          (some leftBlock) word) ≠
      liftedAccepting (quotientDFA A)
        (List.foldl
          (fun current symbol =>
            liftedTransition (quotientDFA A) current symbol)
          (some rightBlock) word) := by
  obtain ⟨leftRep, rightRep, hleftRep, hrightRep,
      word, hword, hdist⟩ :=
    distinct_refined_blocks_have_distinguishing_word
      A hwf leftBlock rightBlock hleftBlock hrightBlock hne

  obtain ⟨leftTarget, hleftRun, hleftTarget, hleftOriginal⟩ :=
    quotientRun_corresponds_from
      A hwf leftBlock leftRep hleftBlock hleftRep word hword

  obtain ⟨rightTarget, hrightRun, hrightTarget, hrightOriginal⟩ :=
    quotientRun_corresponds_from
      A hwf rightBlock rightRep hrightBlock hrightRep word hword

  have hleftAccept :
      liftedAccepting (quotientDFA A)
          (List.foldl
            (fun current symbol =>
              liftedTransition (quotientDFA A) current symbol)
            (some leftBlock) word) =
        liftedAccepting A (liftedRunFrom A leftRep word) := by
    rw [hleftRun]
    exact quotientAccepting_corresponds
      A leftTarget (liftedRunFrom A leftRep word)
      hleftTarget hleftOriginal

  have hrightAccept :
      liftedAccepting (quotientDFA A)
          (List.foldl
            (fun current symbol =>
              liftedTransition (quotientDFA A) current symbol)
            (some rightBlock) word) =
        liftedAccepting A (liftedRunFrom A rightRep word) := by
    rw [hrightRun]
    exact quotientAccepting_corresponds
      A rightTarget (liftedRunFrom A rightRep word)
      hrightTarget hrightOriginal

  refine ⟨word, hword, ?_⟩
  intro hquotientEqual
  apply hdist
  calc
    liftedAccepting A (liftedRunFrom A leftRep word) =
        liftedAccepting (quotientDFA A)
          (List.foldl
            (fun current symbol =>
              liftedTransition (quotientDFA A) current symbol)
            (some leftBlock) word) := hleftAccept.symm
    _ =
        liftedAccepting (quotientDFA A)
          (List.foldl
            (fun current symbol =>
              liftedTransition (quotientDFA A) current symbol)
            (some rightBlock) word) := hquotientEqual
    _ =
        liftedAccepting A (liftedRunFrom A rightRep word) := hrightAccept

/-- Extract the transition labels from a data-valued DFA walk. -/
def dfaWalkSymbols
    {A : FiniteDFA Q α}
    {start target : Option Q} :
    DFAWalk A start target → List α
  | .nil _ => []
  | .cons symbol _ _ tail => symbol :: dfaWalkSymbols tail

/-- The labels extracted from a walk are all in the DFA alphabet. -/
theorem dfaWalkSymbols_valid
    {A : FiniteDFA Q α}
    {start target : Option Q}
    (w : DFAWalk A start target) :
    ∀ symbol ∈ dfaWalkSymbols w, symbol ∈ A.alphabet := by
  induction w with
  | nil state =>
      simp [dfaWalkSymbols]
  | @cons state next target symbol hsymbol htransition tail ih =>
      intro item hitem
      simp only [dfaWalkSymbols, List.mem_cons] at hitem
      rcases hitem with heq | htail
      · simpa [heq] using hsymbol
      · exact ih item htail

/-- Running the labels of a walk from its start reaches its endpoint. -/
theorem dfaWalkSymbols_run
    {A : FiniteDFA Q α}
    {start target : Option Q}
    (w : DFAWalk A start target) :
    List.foldl
      (fun current symbol => liftedTransition A current symbol)
      start (dfaWalkSymbols w) = target := by
  induction w with
  | nil state =>
      rfl
  | @cons state next target symbol hsymbol htransition tail ih =>
      simp only [dfaWalkSymbols, List.foldl_cons]
      rw [htransition]
      exact ih


/-- The lifted run from an arbitrary state respects word append. -/
theorem liftedRunFrom_append_generic
    {R : Type} [DecidableEq R]
    (B : FiniteDFA R α)
    (start : Option R)
    (pre suffix : List α) :
    liftedRunFrom B start (pre ++ suffix) =
      liftedRunFrom B (liftedRunFrom B start pre) suffix := by
  simp [liftedRunFrom, List.foldl_append]

/-- A common lifted state after two prefixes gives equal acceptance
for every common suffix. -/
theorem same_lifted_state_same_suffix_acceptance
    {R : Type} [DecidableEq R]
    (B : FiniteDFA R α)
    (leftPrefix rightPrefix suffix : List α)
    (hstate :
      liftedRun B leftPrefix = liftedRun B rightPrefix) :
    accepts B (leftPrefix ++ suffix) =
      accepts B (rightPrefix ++ suffix) := by
  have hstate' := hstate
  change
    List.foldl (fun current symbol =>
      liftedTransition B current symbol) (some B.initial) leftPrefix =
    List.foldl (fun current symbol =>
      liftedTransition B current symbol) (some B.initial) rightPrefix
    at hstate'
  simp only [accepts, liftedRun, List.foldl_append]
  rw [hstate']


/-- Language equivalence from the initial states transfers to
acceptance after any two alphabet-valid access words and suffix. -/
theorem equivalent_languages_preserve_suffix_comparison
    {R : Type} [DecidableEq R]
    (A : FiniteDFA Q α)
    (B : FiniteDFA R α)
    (hEquivalent :
      ∀ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) →
        accepts B word = accepts A word)
    (leftPrefix rightPrefix suffix : List α)
    (hleft : ∀ symbol ∈ leftPrefix, symbol ∈ A.alphabet)
    (hright : ∀ symbol ∈ rightPrefix, symbol ∈ A.alphabet)
    (hsuffix : ∀ symbol ∈ suffix, symbol ∈ A.alphabet) :
    accepts B (leftPrefix ++ suffix) =
      accepts A (leftPrefix ++ suffix) ∧
    accepts B (rightPrefix ++ suffix) =
      accepts A (rightPrefix ++ suffix) := by
  constructor
  · apply hEquivalent
    intro symbol hsymbol
    simp only [List.mem_append] at hsymbol
    rcases hsymbol with hpre | hsuf
    · exact hleft symbol hpre
    · exact hsuffix symbol hsuf
  · apply hEquivalent
    intro symbol hsymbol
    simp only [List.mem_append] at hsymbol
    rcases hsymbol with hpre | hsuf
    · exact hright symbol hpre
    · exact hsuffix symbol hsuf


/-- Every reachable lifted state has an alphabet-valid access word
that reaches it from the initial state. -/
theorem reachable_has_access_word
    (A : FiniteDFA Q α)
    (target : Option Q)
    (hreachable : Reachable A target) :
    ∃ word,
      (∀ symbol ∈ word, symbol ∈ A.alphabet) ∧
      liftedRun A word = target := by
  obtain ⟨walk⟩ := reachable_exists_dfaWalk A hreachable
  refine ⟨dfaWalkSymbols walk, dfaWalkSymbols_valid walk, ?_⟩
  exact dfaWalkSymbols_run walk


/-- If access words for representatives of two final blocks reach
the same state in a language-equivalent competitor, the blocks
must be equal. -/
theorem competitor_access_state_injective_on_blocks
    {R : Type} [DecidableEq R]
    (A : FiniteDFA Q α)
    (B : FiniteDFA R α)
    (hwf : WellFormed A)
    (hEquivalent :
      ∀ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) →
        accepts B word = accepts A word)
    (leftBlock rightBlock : List (Option Q))
    (hleftBlock : leftBlock ∈ refinedPartition A)
    (hrightBlock : rightBlock ∈ refinedPartition A)
    (leftRep rightRep : Option Q)
    (hleftRep : leftRep ∈ leftBlock)
    (hrightRep : rightRep ∈ rightBlock)
    (leftPrefix rightPrefix : List α)
    (hleftValid :
      ∀ symbol ∈ leftPrefix, symbol ∈ A.alphabet)
    (hrightValid :
      ∀ symbol ∈ rightPrefix, symbol ∈ A.alphabet)
    (hleftAccess : liftedRun A leftPrefix = leftRep)
    (hrightAccess : liftedRun A rightPrefix = rightRep)
    (hsame :
      liftedRun B leftPrefix = liftedRun B rightPrefix) :
    leftBlock = rightBlock := by
  by_cases hblocks : leftBlock = rightBlock
  · exact hblocks
  ·
    exfalso
    obtain ⟨sepLeft, sepRight, hsepLeft, hsepRight,
        suffix, hsuffix, hdist⟩ :=
      distinct_refined_blocks_have_distinguishing_word
        A hwf leftBlock rightBlock
        hleftBlock hrightBlock hblocks

    have hleftAgreement :=
      refinedPartition_block_language_agreement
        A hwf suffix hsuffix leftBlock hleftBlock
        leftRep sepLeft hleftRep hsepLeft

    have hrightAgreement :=
      refinedPartition_block_language_agreement
        A hwf suffix hsuffix rightBlock hrightBlock
        rightRep sepRight hrightRep hsepRight

    have hrepresentativesDistinguished :
        liftedAccepting A (liftedRunFrom A leftRep suffix) ≠
          liftedAccepting A (liftedRunFrom A rightRep suffix) := by
      intro heq
      apply hdist
      calc
        liftedAccepting A (liftedRunFrom A sepLeft suffix) =
            liftedAccepting A (liftedRunFrom A leftRep suffix) :=
          hleftAgreement.symm
        _ = liftedAccepting A (liftedRunFrom A rightRep suffix) :=
          heq
        _ = liftedAccepting A (liftedRunFrom A sepRight suffix) :=
          hrightAgreement

    have hcompetitorAgreement :=
      same_lifted_state_same_suffix_acceptance
        B leftPrefix rightPrefix suffix hsame

    have hleftEquivalent :=
      hEquivalent (leftPrefix ++ suffix) (by
        intro symbol hsymbol
        simp only [List.mem_append] at hsymbol
        rcases hsymbol with hpre | hsuf
        · exact hleftValid symbol hpre
        · exact hsuffix symbol hsuf)

    have hrightEquivalent :=
      hEquivalent (rightPrefix ++ suffix) (by
        intro symbol hsymbol
        simp only [List.mem_append] at hsymbol
        rcases hsymbol with hpre | hsuf
        · exact hrightValid symbol hpre
        · exact hsuffix symbol hsuf)

    have hleftRun :
      accepts A (leftPrefix ++ suffix) =
        liftedAccepting A (liftedRunFrom A leftRep suffix) := by
      have haccess := hleftAccess
      change List.foldl (fun current symbol =>
        liftedTransition A current symbol) (some A.initial) leftPrefix =
        leftRep at haccess
      simp only [accepts, liftedRun, List.foldl_append, liftedRunFrom]
      rw [haccess]
    have hrightRun :
      accepts A (rightPrefix ++ suffix) =
        liftedAccepting A (liftedRunFrom A rightRep suffix) := by
      have haccess := hrightAccess
      change List.foldl (fun current symbol =>
        liftedTransition A current symbol) (some A.initial) rightPrefix =
        rightRep at haccess
      simp only [accepts, liftedRun, List.foldl_append, liftedRunFrom]
      rw [haccess]
    apply hrepresentativesDistinguished
    calc
      liftedAccepting A (liftedRunFrom A leftRep suffix) =
          accepts A (leftPrefix ++ suffix) :=
        hleftRun.symm
      _ = accepts B (leftPrefix ++ suffix) :=
        hleftEquivalent.symm
      _ = accepts B (rightPrefix ++ suffix) :=
        hcompetitorAgreement
      _ = accepts A (rightPrefix ++ suffix) :=
        hrightEquivalent
      _ = liftedAccepting A (liftedRunFrom A rightRep suffix) :=
        hrightRun

/-- Every final refined block has an alphabet-valid access word
that reaches its head representative. -/
theorem every_refined_block_has_access_word
    (A : FiniteDFA Q α)
    (block : List (Option Q))
    (hblock : block ∈ refinedPartition A) :
    ∃ word,
      (∀ symbol ∈ word, symbol ∈ A.alphabet) ∧
      liftedRun A word = block.headD none := by
  have hnonempty : block ≠ [] := by
    unfold refinedPartition at hblock
    exact refinePartitionFuel_preserves_nonempty
      A (reachableStates A).length (initialPartition A)
      (initialPartition_blocks_nonempty A) block hblock
  have hhead : block.headD none ∈ block := by
    cases block with
    | nil => contradiction
    | cons head tail => simp
  have hreachable :
      Reachable A (block.headD none) :=
    reachableStates_mem_reachable A
      (refinedPartition_blocks_subset_reachable
        A block hblock (block.headD none) hhead)
  exact reachable_has_access_word A (block.headD none) hreachable


/-- The final quotient partition injects into the reachable lifted
states of any well-formed language-equivalent competitor. -/
theorem competitor_refinedPartition_length_bound
    {R : Type} [DecidableEq R]
    (A : FiniteDFA Q α)
    (B : FiniteDFA R α)
    (hwfA : WellFormed A)
    (hwfB : WellFormed B)
    (hAlphabet : A.alphabet = B.alphabet)
    (hEquivalent :
      ∀ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) →
        accepts B word = accepts A word) :
    (refinedPartition A).length ≤ (reachableStates B).length := by
  classical

  let accessWord := fun (block : List (Option Q)) =>
    if h : block ∈ refinedPartition A then
      Classical.choose
        (every_refined_block_has_access_word A block h)
    else
      []

  have accessSpec :
      ∀ block, (hblock : block ∈ refinedPartition A) →
        (∀ symbol ∈ accessWord block, symbol ∈ A.alphabet) ∧
        liftedRun A (accessWord block) = block.headD none := by
    intro block hblock
    simp only [accessWord, dif_pos hblock]
    exact Classical.choose_spec
      (every_refined_block_has_access_word A block hblock)

  let competitorState := fun (block : List (Option Q)) =>
    liftedRun B (accessWord block)

  have hmap_nodup :
      ∀ blocks : List (List (Option Q)),
        blocks.Nodup →
        (∀ block ∈ blocks, block ∈ refinedPartition A) →
        (∀ block ∈ blocks, block ≠ []) →
        (blocks.map competitorState).Nodup := by
    intro blocks
    induction blocks with
    | nil =>
        intro _ _ _
        simp [competitorState]
    | cons block rest ih =>
        intro hblocks hvalid hnonempty
        simp only [List.map_cons, List.nodup_cons]
        constructor
        · intro hmem
          rcases List.mem_map.mp hmem with
            ⟨other, hother, heq⟩
          have hne : block ≠ other := by
            intro heq'
            subst other
            exact (List.nodup_cons.mp hblocks).1 hother
          have hb := hvalid block (by simp)
          have ho := hvalid other (by simp [hother])
          have hblock_nonempty := hnonempty block (by simp)
          have hother_nonempty := hnonempty other (by simp [hother])
          have hleftRep : block.headD none ∈ block := by
            cases block with
            | nil => exact False.elim (hblock_nonempty rfl)
            | cons head tail => exact List.mem_cons_self
          have hrightRep : other.headD none ∈ other := by
            cases other with
            | nil => exact False.elim (hother_nonempty rfl)
            | cons head tail => exact List.mem_cons_self
          obtain ⟨hleftValid, hleftAccess⟩ :=
            accessSpec block hb
          obtain ⟨hrightValid, hrightAccess⟩ :=
            accessSpec other ho
          have hsame :
              liftedRun B (accessWord block) =
                liftedRun B (accessWord other) := by
            simpa [competitorState] using heq.symm
          have hblocksEq :=
            competitor_access_state_injective_on_blocks
              A B hwfA hEquivalent
              block other hb ho
              (block.headD none) (other.headD none)
              hleftRep hrightRep
              (accessWord block) (accessWord other)
              hleftValid hrightValid
              hleftAccess hrightAccess hsame
          exact hne hblocksEq
        · apply ih
          · exact (List.nodup_cons.mp hblocks).2
          · intro item hitem
            exact hvalid item (by simp [hitem])
          · intro item hitem
            exact hnonempty item (by simp [hitem])

  have hnodup :
      ((refinedPartition A).map competitorState).Nodup :=
    hmap_nodup (refinedPartition A)
      (refinedPartition_nodup A)
      (by intro block hblock; exact hblock)
      (by
        intro block hblock
        unfold refinedPartition at hblock
        exact refinePartitionFuel_preserves_nonempty
          A (reachableStates A).length (initialPartition A)
          (initialPartition_blocks_nonempty A) block hblock)

  have hsubset :
      (refinedPartition A).map competitorState ⊆
        reachableStates B := by
    intro state hstate
    rcases List.mem_map.mp hstate with
      ⟨block, hblock, heq⟩
    have hb : block ∈ refinedPartition A := hblock
    have ⟨hvalid, _⟩ := accessSpec block hb
    have hvalidB :
        ∀ symbol ∈ accessWord block, symbol ∈ B.alphabet := by
      simpa [hAlphabet] using hvalid
    have hreachable :
        Reachable B (liftedRun B (accessWord block)) :=
      liftedRun_reachable B (accessWord block) hvalidB
    rw [← heq]
    exact reachable_mem_reachableStates B hwfB hreachable

  have hlength :=
    List.Nodup.length_le_of_subset hnodup hsubset
  simpa [competitorState] using hlength


/-- The reachable lifted states of a well-formed partial DFA are
bounded by its declared states plus the implicit rejecting sink. -/
theorem reachableStates_length_le_states_succ
    (A : FiniteDFA Q α)
    (hwf : WellFormed A) :
    (reachableStates A).length ≤ A.states.length + 1 := by
  have hsubset : reachableStates A ⊆ liftedStates A := by
    intro state hstate
    exact reachableStates_mem_liftedStates A hwf state hstate
  have hlength :=
    List.Nodup.length_le_of_subset
      (reachableStates_nodup A) hsubset
  simpa [liftedStates] using hlength

/-- General state-count lower bound for a language-equivalent
well-formed partial-DFA competitor. The extra state accounts for
the competitor's implicit rejecting sink. -/
theorem quotient_state_count_lower_bound
    {R : Type} [DecidableEq R]
    (A : FiniteDFA Q α)
    (B : FiniteDFA R α)
    (hwfA : WellFormed A)
    (hwfB : WellFormed B)
    (hAlphabet : A.alphabet = B.alphabet)
    (hEquivalent :
      ∀ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) →
        accepts B word = accepts A word) :
    (refinedPartition A).length ≤ B.states.length + 1 := by
  have hquotient :=
    competitor_refinedPartition_length_bound
      A B hwfA hwfB hAlphabet hEquivalent
  have hreachable :=
    reachableStates_length_le_states_succ B hwfB
  omega




/--
Every quotient state has a defined transition for every symbol
in the declared alphabet. Thus the quotient is total on its
declared state space and alphabet.
-/
theorem quotientDFA_transition_total
    (A : FiniteDFA Q α)
    (hwf : WellFormed A)
    (block : List (Option Q))
    (hblock : block ∈ refinedPartition A)
    (symbol : α)
    (hsymbol : symbol ∈ A.alphabet) :
    ∃ target,
      (quotientDFA A).transition block symbol = some target ∧
      target ∈ (quotientDFA A).states := by
  obtain ⟨representative, hhead, hrepresentative⟩ :=
    refinedPartition_head_mem A block hblock
  obtain ⟨target, htransition, _hsuccessor⟩ :=
    quotientTransition_corresponds
      A hwf block representative symbol
      hblock hrepresentative hsymbol
  refine ⟨target, ?_, ?_⟩
  · simpa [quotientDFA] using htransition
  · exact (quotientDFA_wellFormed A hwf).2.2
      block symbol target hblock hsymbol
      (by simpa [quotientDFA] using htransition)


/--
The quotient construction is a reachable, language-preserving,
pairwise distinguishable DFA. Its state count is minimal up to the
implicit rejecting sink required by the semantics of partial DFAs:
for every well-formed language-equivalent partial-DFA competitor, the
quotient has at most one more state than the competitor's declared
state list.
-/
theorem quotientDFA_is_minimal
    (A : FiniteDFA Q α)
    (hwf : WellFormed A) :
    WellFormed (quotientDFA A) ∧
    (∀ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) →
      accepts (quotientDFA A) word = accepts A word) ∧
    (∀ block, block ∈ refinedPartition A →
      ∀ symbol, symbol ∈ A.alphabet →
        ∃ target,
          (quotientDFA A).transition block symbol = some target ∧
          target ∈ (quotientDFA A).states) ∧
    (∀ block, block ∈ refinedPartition A →
      Reachable (quotientDFA A) (some block)) ∧
    (∀ leftBlock rightBlock,
      leftBlock ∈ refinedPartition A →
      rightBlock ∈ refinedPartition A →
      leftBlock ≠ rightBlock →
      ∃ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) ∧
        liftedAccepting (quotientDFA A)
          (List.foldl
            (fun current symbol =>
              liftedTransition (quotientDFA A) current symbol)
            (some leftBlock) word) ≠
        liftedAccepting (quotientDFA A)
          (List.foldl
            (fun current symbol =>
              liftedTransition (quotientDFA A) current symbol)
            (some rightBlock) word)) ∧
    (∀ {R : Type} [DecidableEq R] (B : FiniteDFA R α),
      WellFormed B →
      A.alphabet = B.alphabet →
      (∀ word, (∀ symbol ∈ word, symbol ∈ A.alphabet) →
        accepts B word = accepts A word) →
      (quotientDFA A).states.length ≤ B.states.length + 1) := by
  refine ⟨quotientDFA_wellFormed A hwf, ?_, ?_, ?_, ?_, ?_⟩
  · intro word hword
    exact quotient_accepts_iff A hwf word hword
  · intro block hblock symbol hsymbol
    exact quotientDFA_transition_total
      A hwf block hblock symbol hsymbol
  · intro block hblock
    exact quotient_every_block_reachable A hwf block hblock
  · intro leftBlock rightBlock hleft hright hne
    exact quotient_distinct_blocks_distinguishable
      A hwf leftBlock rightBlock hleft hright hne
  · intro R inst B hwfB hAlphabet hEquivalent
    simpa [quotientDFA] using
      (quotient_state_count_lower_bound
        A B hwf hwfB hAlphabet hEquivalent)

end FormalAutomata.Minimize
