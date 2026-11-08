import Std

namespace FormalAutomata.Epsilon

/-- An NFA with a separate epsilon-transition function. -/
structure ENFA (Q α : Type) where
  states : List Q
  alphabet : List α
  initial : List Q
  accepting : List Q
  epsilon : Q → List Q
  transition : Q → α → List Q

variable {Q α : Type} [DecidableEq Q]

/-- One epsilon-transition from a set of states. -/
def epsilonStep (A : ENFA Q α) (current : List Q) : List Q :=
  (current.flatMap A.epsilon).eraseDups

/--
Compute epsilon closure by repeatedly following epsilon edges.
The fuel is the number of declared states.
-/
def epsilonClosureFuel (A : ENFA Q α) : Nat → List Q → List Q
  | 0, current => current
  | n + 1, current =>
      epsilonClosureFuel A n ((current ++ epsilonStep A current).eraseDups)

/-- Epsilon closure of a set of states. -/
def epsilonClosure (A : ENFA Q α) (current : List Q) : List Q :=
  epsilonClosureFuel A A.states.length current

/-- Consume one input symbol, then follow all epsilon transitions. -/
def step (A : ENFA Q α) (current : List Q) (symbol : α) : List Q :=
  epsilonClosure A
    ((epsilonClosure A current).flatMap
      (fun q => A.transition q symbol))

/-- Execute a word, including epsilon closure before the first symbol. -/
def run (A : ENFA Q α) (word : List α) : List Q :=
  word.foldl (fun current symbol => step A current symbol)
    (epsilonClosure A A.initial)

/-- Accept if some reachable state is accepting. -/
def accepts (A : ENFA Q α) (word : List α) : Bool :=
  (run A word).any fun q => A.accepting.contains q

/-- A path may traverse epsilon edges without consuming input. -/
inductive Path (A : ENFA Q α) : Q → List α → Q → Prop
  | nil (q : Q) : Path A q [] q
  | epsilon {q q' r : Q} {word : List α}
      (hedge : q' ∈ A.epsilon q)
      (htail : Path A q' word r) :
      Path A q word r
  | symbol {q q' r : Q} {a : α} {word : List α}
      (hedge : q' ∈ A.transition q a)
      (htail : Path A q' word r) :
      Path A q (a :: word) r

/-- Acceptance defined independently through an accepting path. -/
def acceptsPath (A : ENFA Q α) (word : List α) : Prop :=
  ∃ q₀ qf, q₀ ∈ A.initial ∧
    qf ∈ A.accepting ∧ Path A q₀ word qf

/-- Every initial state must be declared. -/
def WellFormed (A : ENFA Q α) : Prop :=
  (∀ q, q ∈ A.initial → q ∈ A.states) ∧
  (∀ q, q ∈ A.accepting → q ∈ A.states) ∧
  (∀ q q', q ∈ A.states → q' ∈ A.epsilon q → q' ∈ A.states) ∧
  (∀ q a q', q ∈ A.states → a ∈ A.alphabet →
    q' ∈ A.transition q a → q' ∈ A.states)

/-- Reflexive-transitive reachability using epsilon transitions only. -/
inductive EpsilonPath (A : ENFA Q α) : Q → Q → Prop
  | nil (q : Q) : EpsilonPath A q q
  | cons {q q' r : Q}
      (hedge : q' ∈ A.epsilon q)
      (htail : EpsilonPath A q' r) :
      EpsilonPath A q r


/-- A path consuming no symbols consists only of epsilon transitions. -/
theorem Path.toEpsilonPath
    {A : ENFA Q α} {q r : Q} {word : List α}
    (h : Path A q word r) (hword : word = []) :
    EpsilonPath A q r := by
  induction h with
  | nil q =>
      exact EpsilonPath.nil q
  | epsilon hedge htail ih =>
      exact EpsilonPath.cons hedge (ih hword)
  | @symbol q q' r a word hedge htail ih =>
      simp at hword

/-- Every epsilon path is a path consuming the empty word. -/
theorem EpsilonPath.toEmptyPath
    {A : ENFA Q α} {q r : Q}
    (h : EpsilonPath A q r) :
    Path A q [] r := by
  induction h with
  | nil q =>
      exact Path.nil q
  | cons hedge htail ih =>
      exact Path.epsilon hedge ih

/-- Prepend an epsilon path to a path without changing its input word. -/
theorem EpsilonPath.prependPath
    {A : ENFA Q α} {q p r : Q} {word : List α}
    (hpre : EpsilonPath A q p)
    (htail : Path A p word r) :
    Path A q word r := by
  induction hpre with
  | nil q =>
      exact htail
  | cons hedge hrest ih =>
      exact Path.epsilon hedge (ih htail)

/-- Factor a path consuming one symbol into epsilon-prefix, symbol-edge,
and epsilon-suffix components. -/
theorem Path.toSingleSymbolFactorization
    {A : ENFA Q α} {q r : Q} {word : List α} (a : α)
    (h : Path A q word r) (hword : word = [a]) :
    ∃ p s, EpsilonPath A q p ∧
      s ∈ A.transition p a ∧ EpsilonPath A s r := by
  induction h with
  | nil q =>
      simp at hword
  | epsilon hedge htail ih =>
      rcases ih hword with ⟨p, s, hpre, hedge', hpost⟩
      exact ⟨p, s, EpsilonPath.cons hedge hpre, hedge', hpost⟩
  | @symbol q q' r b word hedge htail ih =>
      cases hword
      exact ⟨q, q', EpsilonPath.nil q, hedge,
        Path.toEpsilonPath htail rfl⟩

/-- A path consuming exactly one symbol has precisely the expected
epsilon-prefix / symbol-transition / epsilon-suffix structure. -/
theorem Path.singleSymbol_iff
    {A : ENFA Q α} {q r : Q} (a : α) :
    Path A q [a] r ↔
      ∃ p s, EpsilonPath A q p ∧
        s ∈ A.transition p a ∧ EpsilonPath A s r := by
  constructor
  · intro h
    exact Path.toSingleSymbolFactorization a h rfl
  · rintro ⟨p, s, hpre, hedge, hpost⟩
    exact EpsilonPath.prependPath hpre
      (Path.symbol hedge (EpsilonPath.toEmptyPath hpost))

/--
Concatenate two paths whose endpoint and starting point agree.
The resulting path consumes the concatenation of their words.
-/
theorem Path.append
    {A : ENFA Q α} {q p r : Q}
    {u v : List α}
    (h₁ : Path A q u p)
    (h₂ : Path A p v r) :
    Path A q (u ++ v) r := by
  induction h₁ with
  | nil q =>
      simpa using h₂
  | epsilon hedge htail ih =>
      exact Path.epsilon hedge (ih h₂)
  | @symbol q q' p a word hedge htail ih =>
      exact Path.symbol hedge (ih h₂)

/--
Split a path at an input-word boundary. Epsilon transitions at the
boundary are retained in the second path.
-/
theorem Path.split
    {A : ENFA Q α} {q r : Q}
    {word u v : List α}
    (h : Path A q word r)
    (hword : word = u ++ v) :
    ∃ p, Path A q u p ∧ Path A p v r := by
  induction h generalizing u v with
  | nil q =>
      simp at hword
      rcases hword with ⟨rfl, rfl⟩
      exact ⟨q, Path.nil q, Path.nil q⟩
  | epsilon hedge htail ih =>
      rcases ih hword with ⟨p, hleft, hright⟩
      exact ⟨p, Path.epsilon hedge hleft, hright⟩
  | @symbol q q' r a word hedge htail ih =>
      cases u with
      | nil =>
          simp at hword
          subst v
          exact ⟨q, Path.nil q, Path.symbol hedge htail⟩
      | cons b u =>
          simp only [List.cons_append, List.cons.injEq] at hword
          rcases hword with ⟨rfl, hword⟩
          rcases ih hword with ⟨p, hleft, hright⟩
          exact ⟨p, Path.symbol hedge hleft, hright⟩

/--
A data-valued epsilon walk. Unlike `EpsilonPath`, this can be
inspected recursively to calculate its length and vertex list.
-/
inductive EpsilonWalk (A : ENFA Q α) : Q → Q → Type
  | nil (q : Q) : EpsilonWalk A q q
  | cons {q q' r : Q}
      (hedge : q' ∈ A.epsilon q)
      (tail : EpsilonWalk A q' r) :
      EpsilonWalk A q r

/-- Number of edges in a data-valued epsilon walk. -/
def EpsilonWalk.length {A : ENFA Q α} :
    {q r : Q} → EpsilonWalk A q r → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ tail => tail.length + 1

/-- All vertices visited by a walk, including both endpoints. -/
def EpsilonWalk.vertices {A : ENFA Q α} :
    {q r : Q} → EpsilonWalk A q r → List Q
  | q, _, .nil _ => [q]
  | q, _, .cons _ tail => q :: tail.vertices

/--
Take the suffix of a walk beginning at a state known to occur
in its vertex list.
-/
def EpsilonWalk.suffixFrom {A : ENFA Q α} :
    {q r s : Q} → (w : EpsilonWalk A q r) →
      s ∈ w.vertices → EpsilonWalk A s r
  | q, _, s, .nil _, hs => by
      have h : s = q := by
        simpa [EpsilonWalk.vertices] using hs
      cases h
      exact EpsilonWalk.nil q
  | q, r, s, .cons hedge tail, hs => by
      by_cases h : s = q
      · cases h
        exact EpsilonWalk.cons hedge tail
      · have hs' : s ∈ tail.vertices := by
          simp only [EpsilonWalk.vertices, List.mem_cons] at hs
          rcases hs with hsq | htail
          · exact False.elim (h hsq)
          · exact htail
        exact EpsilonWalk.suffixFrom tail hs'

/--
Taking a suffix never increases the number of edges in a walk.
-/
theorem EpsilonWalk.suffixFrom_length_le
    {A : ENFA Q α} {q r s : Q}
    (w : EpsilonWalk A q r) (hs : s ∈ w.vertices) :
    (w.suffixFrom hs).length ≤ w.length := by
  induction w with
  | nil q =>
      have h : s = q := by
        simpa [EpsilonWalk.vertices] using hs
      subst s
      simp [EpsilonWalk.suffixFrom, EpsilonWalk.length]
  | @cons q q' r hedge tail ih =>
      simp only [EpsilonWalk.vertices, List.mem_cons] at hs
      by_cases h : s = q
      · subst s
        simp [EpsilonWalk.suffixFrom, EpsilonWalk.length]
      · have hs' : s ∈ tail.vertices := by
          rcases hs with hsq | htail
          · exact False.elim (h hsq)
          · exact htail
        have hle := ih hs'
        simp [EpsilonWalk.suffixFrom, h, EpsilonWalk.length]
        omega

/--
If the initial state occurs again later in a walk, taking the
suffix from that occurrence produces a strictly shorter walk
with the same endpoints.
-/
theorem EpsilonWalk.remove_initial_cycle
    {A : ENFA Q α} {q q' r : Q}
    (hedge : q' ∈ A.epsilon q)
    (tail : EpsilonWalk A q' r)
    (hcycle : q ∈ tail.vertices) :
    ∃ w : EpsilonWalk A q r,
      w.length < (EpsilonWalk.cons hedge tail).length := by
  let w : EpsilonWalk A q r := tail.suffixFrom hcycle
  refine ⟨w, ?_⟩
  have hle := EpsilonWalk.suffixFrom_length_le tail hcycle
  change w.length < tail.length + 1
  exact Nat.lt_succ_of_le hle

/--
A suffix of a walk with no repeated vertices also has no
repeated vertices.
-/
theorem EpsilonWalk.suffixFrom_nodup
    {A : ENFA Q α} {q r s : Q}
    (w : EpsilonWalk A q r)
    (hs : s ∈ w.vertices)
    (hnd : w.vertices.Nodup) :
    (w.suffixFrom hs).vertices.Nodup := by
  induction w with
  | nil q =>
      have h : s = q := by
        simpa [EpsilonWalk.vertices] using hs
      subst s
      simp [EpsilonWalk.suffixFrom, EpsilonWalk.vertices]
  | @cons q q' r hedge tail ih =>
      have hnd' :
          q ∉ tail.vertices ∧ tail.vertices.Nodup := by
        simpa [EpsilonWalk.vertices, List.nodup_cons] using hnd
      rcases hnd' with ⟨_, htail⟩
      by_cases h : s = q
      · subst s
        simpa [EpsilonWalk.suffixFrom, EpsilonWalk.vertices] using hnd
      · have hs' : s ∈ tail.vertices := by
          have hs'' : s = q ∨ s ∈ tail.vertices := by
            simpa [EpsilonWalk.vertices, List.mem_cons] using hs
          rcases hs'' with hs_q | hs_tail
          · exact False.elim (h hs_q)
          · exact hs_tail
        simpa [EpsilonWalk.suffixFrom, h, EpsilonWalk.vertices] using
          ih hs' htail

/--
Every vertex in a suffix was already a vertex of the original walk.
-/
theorem EpsilonWalk.suffixFrom_vertices_subset
    {A : ENFA Q α} {q r s : Q}
    (w : EpsilonWalk A q r)
    (hs : s ∈ w.vertices) :
    (w.suffixFrom hs).vertices ⊆ w.vertices := by
  induction w with
  | nil q =>
      have h : s = q := by
        simpa [EpsilonWalk.vertices] using hs
      subst s
      intro x hx
      simpa [EpsilonWalk.suffixFrom, EpsilonWalk.vertices] using hx
  | @cons q q' r hedge tail ih =>
      by_cases h : s = q
      · subst s
        intro x hx
        simpa [EpsilonWalk.suffixFrom, EpsilonWalk.vertices] using hx
      · have hs' : s ∈ tail.vertices := by
          have hs'' : s = q ∨ s ∈ tail.vertices := by
            simpa [EpsilonWalk.vertices, List.mem_cons] using hs
          rcases hs'' with hs_q | hs_tail
          · exact False.elim (h hs_q)
          · exact hs_tail
        intro x hx
        have hx' : x ∈ (tail.suffixFrom hs').vertices := by
          simpa [EpsilonWalk.suffixFrom, h, EpsilonWalk.vertices] using hx
        have hmem := ih hs' hx'
        exact List.mem_cons_of_mem q hmem

/--
Every finite epsilon walk can be replaced by a walk with the
same endpoints and no repeated vertices. The replacement uses
only vertices from the original walk.
-/
theorem EpsilonWalk.exists_nodup
    {A : ENFA Q α} {q r : Q}
    (w : EpsilonWalk A q r) :
    ∃ w' : EpsilonWalk A q r,
      w'.vertices.Nodup ∧ w'.vertices ⊆ w.vertices := by
  induction w with
  | nil q =>
      exact ⟨EpsilonWalk.nil q, by simp [EpsilonWalk.vertices],
        by simp [EpsilonWalk.vertices]⟩
  | @cons q q' r hedge tail ih =>
      obtain ⟨tail', htail_nodup, htail_subset⟩ := ih
      by_cases hcycle : q ∈ tail'.vertices
      · refine ⟨tail'.suffixFrom hcycle, ?_, ?_⟩
        · exact EpsilonWalk.suffixFrom_nodup tail' hcycle htail_nodup
        · intro x hx
          exact List.mem_cons_of_mem q
            (htail_subset
              (EpsilonWalk.suffixFrom_vertices_subset tail' hcycle hx))
      · refine ⟨EpsilonWalk.cons hedge tail', ?_, ?_⟩
        · simp only [EpsilonWalk.vertices, List.nodup_cons]
          exact ⟨hcycle, htail_nodup⟩
        · intro x hx
          simp only [EpsilonWalk.vertices, List.mem_cons] at hx ⊢
          rcases hx with hxq | hxt
          · exact Or.inl hxq
          · exact Or.inr (htail_subset hxt)

/--
Every vertex of an epsilon walk belongs to the declared state list,
provided the automaton is well-formed and the starting state is declared.
-/
theorem EpsilonWalk.vertices_subset_states
    {A : ENFA Q α} {q r : Q}
    (w : EpsilonWalk A q r)
    (hwf : WellFormed A)
    (hq : q ∈ A.states) :
    ∀ x, x ∈ w.vertices → x ∈ A.states := by
  induction w with
  | nil q =>
      intro x hx
      simp [EpsilonWalk.vertices] at hx
      simpa [hx] using hq
  | @cons q q' r hedge tail ih =>
      intro x hx
      simp only [EpsilonWalk.vertices, List.mem_cons] at hx
      rcases hx with hxq | hxtail
      · simpa [hxq] using hq
      · exact ih (hwf.2.2.1 q q' hq hedge) x hxtail

/-- A walk with `n` edges visits exactly `n + 1` vertices. -/
theorem EpsilonWalk.length_vertices
    (A : ENFA Q α) {q r : Q} (w : EpsilonWalk A q r) :
    w.vertices.length = w.length + 1 := by
  induction w with
  | nil q =>
      rfl
  | @cons q q' r hedge tail ih =>
      simp [EpsilonWalk.vertices, EpsilonWalk.length, ih]

/--
Every epsilon walk starting in a declared state has a simple
replacement whose number of vertices is bounded by the number
of declared states.
-/
theorem EpsilonWalk.exists_nodup_length_bound
    {A : ENFA Q α} {q r : Q}
    (w : EpsilonWalk A q r)
    (hwf : WellFormed A)
    (hq : q ∈ A.states) :
    ∃ w' : EpsilonWalk A q r,
      w'.vertices.Nodup ∧
      w'.vertices ⊆ w.vertices ∧
      w'.length + 1 ≤ A.states.length := by
  obtain ⟨w', hnodup, hsubset⟩ :=
    EpsilonWalk.exists_nodup w
  have hstates : ∀ x, x ∈ w'.vertices → x ∈ A.states :=
    w'.vertices_subset_states hwf hq
  have hlen : w'.vertices.length ≤ A.states.length :=
    List.Nodup.length_le_of_subset hnodup hstates
  have hbound : w'.length + 1 ≤ A.states.length := by
    simpa [EpsilonWalk.length_vertices] using hlen
  exact ⟨w', hnodup, hsubset, hbound⟩

/-- Every proposition-valued epsilon path has a data-valued witness. -/
theorem EpsilonPath.toEpsilonWalk
    (A : ENFA Q α) {q r : Q}
    (h : EpsilonPath A q r) :
    Nonempty (EpsilonWalk A q r) := by
  induction h with
  | nil q =>
      exact ⟨EpsilonWalk.nil q⟩
  | cons hedge _ ih =>
      obtain ⟨tail⟩ := ih
      exact ⟨EpsilonWalk.cons hedge tail⟩

/--
An epsilon path with exactly `n` edges.
The length is an index in `Prop`, so this remains usable in logical proofs.
-/
inductive EpsilonPathN (A : ENFA Q α) : Nat → Q → Q → Prop
  | nil (q : Q) : EpsilonPathN A 0 q q
  | cons {n : Nat} {q q' r : Q}
      (hedge : q' ∈ A.epsilon q)
      (htail : EpsilonPathN A n q' r) :
      EpsilonPathN A (n + 1) q r

/-- Convert a data-valued walk into a length-indexed path. -/
theorem EpsilonWalk.toEpsilonPathN
    {A : ENFA Q α} {q r : Q}
    (w : EpsilonWalk A q r) :
    EpsilonPathN A w.length q r := by
  induction w with
  | nil q =>
      exact EpsilonPathN.nil q
  | @cons q q' r hedge tail ih =>
      simpa [EpsilonWalk.length] using EpsilonPathN.cons hedge ih

/-- A length-indexed path is an ordinary epsilon path. -/
theorem EpsilonPathN.toEpsilonPath
    (A : ENFA Q α) {n : Nat} {q r : Q}
    (h : EpsilonPathN A n q r) :
    EpsilonPath A q r := by
  induction h with
  | nil q =>
      exact EpsilonPath.nil q
  | cons hedge _ ih =>
      exact EpsilonPath.cons hedge ih

/-- Every ordinary epsilon path has some finite edge count. -/
theorem EpsilonPath.exists_length
    (A : ENFA Q α) {q r : Q}
    (h : EpsilonPath A q r) :
    ∃ n, EpsilonPathN A n q r := by
  induction h with
  | nil q =>
      exact ⟨0, EpsilonPathN.nil q⟩
  | @cons q q' r hedge _ ih =>
      obtain ⟨n, htail⟩ := ih
      exact ⟨n + 1, EpsilonPathN.cons hedge htail⟩

/-- Membership in one epsilon step means there was a source state and edge. -/
theorem mem_epsilonStep_iff
    (A : ENFA Q α) (current : List Q) (r : Q) :
    r ∈ epsilonStep A current ↔
      ∃ q, q ∈ current ∧ r ∈ A.epsilon q := by
  simp [epsilonStep]

/--
A path of exactly `n` epsilon edges is included after `n` closure
expansions, provided its starting state is in the initial list.
-/
theorem mem_epsilonClosureFuel_of_epsilonPathN
    (A : ENFA Q α) {n : Nat} {q r : Q}
    (hpath : EpsilonPathN A n q r)
    (current : List Q) (hq : q ∈ current) :
    r ∈ epsilonClosureFuel A n current := by
  induction hpath generalizing current with
  | nil q =>
      simpa [epsilonClosureFuel] using hq
  | @cons n q q' r hedge htail ih =>
      change r ∈ epsilonClosureFuel A n
        ((current ++ epsilonStep A current).eraseDups)
      apply ih ((current ++ epsilonStep A current).eraseDups)
      have hq' : q' ∈ epsilonStep A current :=
        (mem_epsilonStep_iff A current q').2 ⟨q, hq, hedge⟩
      simp [hq']

/-- Epsilon-only reachability is transitive. -/
theorem EpsilonPath.trans
    (A : ENFA Q α) {q r s : Q}
    (h₁ : EpsilonPath A q r)
    (h₂ : EpsilonPath A r s) :
    EpsilonPath A q s := by
  induction h₁ with
  | nil _ =>
      exact h₂
  | @cons q q' r hedge _ ih =>
      exact EpsilonPath.cons hedge (ih h₂)

/-- Epsilon closure fuel preserves every state in its input list. -/
theorem mem_epsilonClosureFuel_of_mem
    (A : ENFA Q α) (fuel : Nat) (current : List Q) (q : Q)
    (h : q ∈ current) :
    q ∈ epsilonClosureFuel A fuel current := by
  induction fuel generalizing current with
  | zero =>
      simpa [epsilonClosureFuel] using h
  | succ fuel ih =>
      change q ∈ epsilonClosureFuel A fuel
        ((current ++ epsilonStep A current).eraseDups)
      apply ih
      simpa using (List.mem_append.mpr (Or.inl h))

/--
A path of `n` epsilon edges is included with any closure-fuel
budget at least `n`.
-/
theorem mem_epsilonClosureFuel_of_epsilonPathN_le
    (A : ENFA Q α) {n fuel : Nat} {q r : Q}
    (hpath : EpsilonPathN A n q r)
    (hle : n ≤ fuel)
    (current : List Q) (hq : q ∈ current) :
    r ∈ epsilonClosureFuel A fuel current := by
  induction hpath generalizing fuel current with
  | nil q =>
      exact mem_epsilonClosureFuel_of_mem A fuel current q hq
  | @cons n q q' r hedge htail ih =>
      cases fuel with
      | zero =>
          omega
      | succ fuel =>
          have hle' : n ≤ fuel := by omega
          change r ∈ epsilonClosureFuel A fuel
            ((current ++ epsilonStep A current).eraseDups)
          apply ih hle'
          have hq' : q' ∈ epsilonStep A current :=
            (mem_epsilonStep_iff A current q').2 ⟨q, hq, hedge⟩
          simp [hq']

/--
Every epsilon-reachable state from a declared starting state is
included in the finite epsilon closure.
-/
theorem mem_epsilonClosure_of_epsilonPath
    (A : ENFA Q α) (hwf : WellFormed A)
    {q r : Q}
    (hpath : EpsilonPath A q r)
    (hq : q ∈ A.states) :
    r ∈ epsilonClosure A [q] := by
  let w : EpsilonWalk A q r :=
    Classical.choice (EpsilonPath.toEpsilonWalk A hpath)
  obtain ⟨w', hnodup, hsubset, hbound⟩ :=
    EpsilonWalk.exists_nodup_length_bound w hwf hq
  have hlen : w'.length ≤ A.states.length := by
    omega
  have hpathN : EpsilonPathN A w'.length q r :=
    EpsilonWalk.toEpsilonPathN w'
  have hmem :
      r ∈ epsilonClosureFuel A A.states.length [q] :=
    mem_epsilonClosureFuel_of_epsilonPathN_le
      A hpathN hlen [q] (by simp)
  simpa [epsilonClosure] using hmem

/--
Every epsilon-reachable state from a declared state in the input
list is included in the finite epsilon closure of that list.
-/
theorem mem_epsilonClosure_of_epsilonPath_from_mem
    (A : ENFA Q α) (hwf : WellFormed A)
    (current : List Q)
    (hcurrent : ∀ q, q ∈ current → q ∈ A.states)
    {q r : Q}
    (hpath : EpsilonPath A q r)
    (hq : q ∈ current) :
    r ∈ epsilonClosure A current := by
  let w : EpsilonWalk A q r :=
    Classical.choice (EpsilonPath.toEpsilonWalk A hpath)
  obtain ⟨w', hnodup, hsubset, hbound⟩ :=
    EpsilonWalk.exists_nodup_length_bound w hwf (hcurrent q hq)
  have hlen : w'.length ≤ A.states.length := by
    omega
  have hpathN : EpsilonPathN A w'.length q r :=
    EpsilonWalk.toEpsilonPathN w'
  have hmem :
      r ∈ epsilonClosureFuel A A.states.length current :=
    mem_epsilonClosureFuel_of_epsilonPathN_le
      A hpathN hlen current hq
  simpa [epsilonClosure] using hmem

/-- One epsilon expansion includes every state in the epsilon step. -/
theorem mem_epsilonClosureFuel_of_mem_epsilonStep
    (A : ENFA Q α) (fuel : Nat) (current : List Q) (r : Q)
    (h : r ∈ epsilonStep A current) :
    r ∈ epsilonClosureFuel A (fuel + 1) current := by
  change r ∈ epsilonClosureFuel A fuel
    ((current ++ epsilonStep A current).eraseDups)
  apply mem_epsilonClosureFuel_of_mem
  simpa using (List.mem_append.mpr (Or.inr h))

/-- Every finite epsilon path is included with some finite closure fuel. -/
theorem mem_epsilonClosureFuel_of_epsilonPath
    (A : ENFA Q α) {q r : Q}
    (hpath : EpsilonPath A q r) :
    ∀ current, q ∈ current →
      ∃ fuel, r ∈ epsilonClosureFuel A fuel current := by
  induction hpath with
  | nil q =>
      intro current hq
      exact ⟨0, by simpa [epsilonClosureFuel] using hq⟩
  | @cons q q' r hedge htail ih =>
      intro current hq
      have hq' : q' ∈ epsilonStep A current :=
        (mem_epsilonStep_iff A current q').2 ⟨q, hq, hedge⟩
      let expanded := (current ++ epsilonStep A current).eraseDups
      have hq'expanded : q' ∈ expanded := by
        simp [expanded, hq']
      obtain ⟨fuel, hr⟩ := ih expanded hq'expanded
      refine ⟨fuel + 1, ?_⟩
      change r ∈ epsilonClosureFuel A fuel expanded
      exact hr

/-- Well-formed epsilon closure stays within the declared state set. -/
theorem mem_epsilonClosureFuel_subset_states
    (A : ENFA Q α) (hwf : WellFormed A)
    (fuel : Nat) (current : List Q)
    (hcurrent : ∀ q, q ∈ current → q ∈ A.states)
    (r : Q) (h : r ∈ epsilonClosureFuel A fuel current) :
    r ∈ A.states := by
  induction fuel generalizing current with
  | zero =>
      simpa [epsilonClosureFuel] using hcurrent r h
  | succ fuel ih =>
      let expanded := (current ++ epsilonStep A current).eraseDups
      change r ∈ epsilonClosureFuel A fuel expanded at h
      apply ih expanded
      · intro q hq
        have hq' : q ∈ current ∨ q ∈ epsilonStep A current := by
          simpa [expanded] using hq
        cases hq' with
        | inl hmem =>
            exact hcurrent q hmem
        | inr hstep =>
            obtain ⟨p, hp, hedge⟩ :=
              (mem_epsilonStep_iff A current q).mp hstep
            exact hwf.2.2.1 p q (hcurrent p hp) hedge
      · exact h

/-- Every state produced by closure fuel is epsilon-reachable
from a state in the original input list. -/
theorem mem_epsilonClosureFuel_sound
    (A : ENFA Q α) (fuel : Nat) (current : List Q) (r : Q)
    (h : r ∈ epsilonClosureFuel A fuel current) :
    ∃ q, q ∈ current ∧ EpsilonPath A q r := by
  induction fuel generalizing current with
  | zero =>
      simp [epsilonClosureFuel] at h
      exact ⟨r, h, EpsilonPath.nil r⟩
  | succ fuel ih =>
      change r ∈ epsilonClosureFuel A fuel
        ((current ++ epsilonStep A current).eraseDups) at h
      obtain ⟨q, hq, hpath⟩ :=
        ih ((current ++ epsilonStep A current).eraseDups) h
      have hq' : q ∈ current ∨ q ∈ epsilonStep A current := by
        simpa using hq
      cases hq' with
      | inl hcurrent =>
          exact ⟨q, hcurrent, hpath⟩
      | inr hstep =>
          obtain ⟨p, hp, hedge⟩ :=
            (mem_epsilonStep_iff A current q).mp hstep
          exact ⟨p, hp, EpsilonPath.trans A
            (EpsilonPath.cons hedge (EpsilonPath.nil q)) hpath⟩

/--
For a well-formed ENFA and an input list of declared states,
finite epsilon closure is exactly epsilon reachability from
some state in that input list.
-/
theorem mem_epsilonClosure_iff_epsilonPath
    (A : ENFA Q α) (hwf : WellFormed A)
    (current : List Q)
    (hcurrent : ∀ q, q ∈ current → q ∈ A.states)
    (r : Q) :
    r ∈ epsilonClosure A current ↔
      ∃ q, q ∈ current ∧ EpsilonPath A q r := by
  constructor
  · intro hr
    have hsound :=
      mem_epsilonClosureFuel_sound A A.states.length current r
        (by simpa [epsilonClosure] using hr)
    exact hsound
  · rintro ⟨q, hq, hpath⟩
    exact mem_epsilonClosure_of_epsilonPath_from_mem
      A hwf current hcurrent hpath hq


/--
A well-formed one-symbol step stays within the declared state set.
-/
theorem mem_step_subset_states
    (A : ENFA Q α) (hwf : WellFormed A)
    (current : List Q)
    (hcurrent : ∀ q, q ∈ current → q ∈ A.states)
    (a : α) (ha : a ∈ A.alphabet) :
    ∀ r, r ∈ step A current a → r ∈ A.states := by
  intro r hr
  let middle :=
    (epsilonClosure A current).flatMap
      (fun q => A.transition q a)
  have hmiddle_states :
      ∀ q, q ∈ middle → q ∈ A.states := by
    intro q hq
    rcases List.mem_flatMap.mp (show q ∈ middle from hq) with
      ⟨p, hp, htransition⟩
    have hp_state : p ∈ A.states :=
      mem_epsilonClosureFuel_subset_states
        A hwf A.states.length current hcurrent p
        (by simpa [epsilonClosure] using hp)
    exact hwf.2.2.2 p a q hp_state ha htransition
  change r ∈ epsilonClosure A middle at hr
  exact mem_epsilonClosureFuel_subset_states
    A hwf A.states.length middle hmiddle_states r
    (by simpa [epsilonClosure] using hr)

/--
One-symbol step is exactly epsilon reachability, followed by one
transition on the input symbol, followed by epsilon reachability.
-/
theorem mem_step_iff
    (A : ENFA Q α) (hwf : WellFormed A)
    (current : List Q)
    (hcurrent : ∀ q, q ∈ current → q ∈ A.states)
    (a : α) (ha : a ∈ A.alphabet) (r : Q) :
    r ∈ step A current a ↔
      ∃ q p s, q ∈ current ∧
        EpsilonPath A q p ∧
        s ∈ A.transition p a ∧
        EpsilonPath A s r := by
  let middle :=
    (epsilonClosure A current).flatMap
      (fun q => A.transition q a)

  have hmiddle_states :
      ∀ s, s ∈ middle → s ∈ A.states := by
    intro s hs
    rcases List.mem_flatMap.mp (show s ∈ middle from hs) with
      ⟨p, hp, htransition⟩
    have hp_state : p ∈ A.states :=
      mem_epsilonClosureFuel_subset_states
        A hwf A.states.length current hcurrent p
        (by simpa [epsilonClosure] using hp)
    exact hwf.2.2.2 p a s hp_state ha htransition

  change r ∈ epsilonClosure A middle ↔ _
  rw [mem_epsilonClosure_iff_epsilonPath
    A hwf middle hmiddle_states r]
  constructor
  · rintro ⟨s, hs, hpost⟩
    rcases List.mem_flatMap.mp
      (show s ∈ middle from hs) with
      ⟨p, hp, htransition⟩
    rcases (mem_epsilonClosure_iff_epsilonPath
      A hwf current hcurrent p).mp hp with
      ⟨q, hq, hpre⟩
    exact ⟨q, p, s, hq, hpre, htransition, hpost⟩
  · rintro ⟨q, p, s, hq, hpre, htransition, hpost⟩
    have hp : p ∈ epsilonClosure A current :=
      (mem_epsilonClosure_iff_epsilonPath
        A hwf current hcurrent p).mpr
        ⟨q, hq, hpre⟩
    have hs : s ∈ middle :=
      List.mem_flatMap.mpr ⟨p, hp, htransition⟩
    exact ⟨s, hs, hpost⟩

/--
The executable one-symbol step agrees exactly with the inductive
path relation for a word containing that one symbol.
-/
theorem mem_step_iff_path
    (A : ENFA Q α) (hwf : WellFormed A)
    (current : List Q)
    (hcurrent : ∀ q, q ∈ current → q ∈ A.states)
    (a : α) (ha : a ∈ A.alphabet) (r : Q) :
    r ∈ step A current a ↔
      ∃ q, q ∈ current ∧ Path A q [a] r := by
  rw [mem_step_iff A hwf current hcurrent a ha r]
  constructor
  · rintro ⟨q, p, s, hq, hpre, hedge, hpost⟩
    exact ⟨q, hq,
      (Path.singleSymbol_iff a).2
        ⟨p, s, hpre, hedge, hpost⟩⟩
  · rintro ⟨q, hq, hpath⟩
    rcases (Path.singleSymbol_iff a).1 hpath with
      ⟨p, s, hpre, hedge, hpost⟩
    exact ⟨q, p, s, hq, hpre, hedge, hpost⟩

/--
Epsilon closure is monotone with respect to inclusion of input lists.
If every state in `current₁` occurs in `current₂`, every state
reachable from `current₁` is also reachable from `current₂`.
-/
theorem mem_epsilonClosure_mono
    (A : ENFA Q α) (hwf : WellFormed A)
    (current₁ current₂ : List Q)
    (hcurrent₁ : ∀ q, q ∈ current₁ → q ∈ A.states)
    (hcurrent₂ : ∀ q, q ∈ current₂ → q ∈ A.states)
    (hsubset : ∀ q, q ∈ current₁ → q ∈ current₂)
    (r : Q)
    (hr : r ∈ epsilonClosure A current₁) :
    r ∈ epsilonClosure A current₂ := by
  have hreach :=
    (mem_epsilonClosure_iff_epsilonPath
      A hwf current₁ hcurrent₁ r).mp hr
  apply (mem_epsilonClosure_iff_epsilonPath
    A hwf current₂ hcurrent₂ r).mpr
  rcases hreach with ⟨q, hq, hpath⟩
  exact ⟨q, hsubset q hq, hpath⟩

/--
Epsilon closure is idempotent with respect to membership:
closing an already-closed list does not add any new states.
-/
theorem mem_epsilonClosure_idempotent
    (A : ENFA Q α) (hwf : WellFormed A)
    (current : List Q)
    (hcurrent : ∀ q, q ∈ current → q ∈ A.states)
    (r : Q) :
    r ∈ epsilonClosure A (epsilonClosure A current) ↔
      r ∈ epsilonClosure A current := by
  have hclosure :
      ∀ q, q ∈ epsilonClosure A current → q ∈ A.states := by
    intro q hq
    exact mem_epsilonClosureFuel_subset_states
      A hwf A.states.length current hcurrent q
      (by simpa [epsilonClosure] using hq)
  constructor
  · intro hr
    have houter :=
      (mem_epsilonClosure_iff_epsilonPath
        A hwf (epsilonClosure A current) hclosure r).mp hr
    rcases houter with ⟨q, hq, hpathQR⟩
    have hinner :=
      (mem_epsilonClosure_iff_epsilonPath
        A hwf current hcurrent q).mp hq
    rcases hinner with ⟨p, hp, hpathPQ⟩
    apply (mem_epsilonClosure_iff_epsilonPath
      A hwf current hcurrent r).mpr
    exact ⟨p, hp, EpsilonPath.trans A hpathPQ hpathQR⟩
  · intro hr
    apply (mem_epsilonClosure_iff_epsilonPath
      A hwf (epsilonClosure A current) hclosure r).mpr
    exact ⟨r, hr, EpsilonPath.nil r⟩

/-- A list is epsilon-closed if it contains every state in its closure. -/
def EpsilonClosed (A : ENFA Q α) (current : List Q) : Prop :=
  ∀ r, r ∈ epsilonClosure A current → r ∈ current

/-- The epsilon closure of a well-formed list is epsilon-closed. -/
theorem epsilonClosure_isClosed
    (A : ENFA Q α) (hwf : WellFormed A)
    (current : List Q)
    (hcurrent : ∀ q, q ∈ current → q ∈ A.states) :
    EpsilonClosed A (epsilonClosure A current) := by
  intro r hr
  exact (mem_epsilonClosure_idempotent
    A hwf current hcurrent r).mp hr

/-- Every well-formed one-symbol step is epsilon-closed. -/
theorem step_isClosed
    (A : ENFA Q α) (hwf : WellFormed A)
    (current : List Q)
    (hcurrent : ∀ q, q ∈ current → q ∈ A.states)
    (a : α) (ha : a ∈ A.alphabet) :
    EpsilonClosed A (step A current a) := by
  let middle :=
    (epsilonClosure A current).flatMap
      (fun q => A.transition q a)
  have hmiddle_states :
      ∀ q, q ∈ middle → q ∈ A.states := by
    intro q hq
    rcases List.mem_flatMap.mp (show q ∈ middle from hq) with
      ⟨p, hp, htransition⟩
    have hp_state : p ∈ A.states :=
      mem_epsilonClosureFuel_subset_states
        A hwf A.states.length current hcurrent p
        (by simpa [epsilonClosure] using hp)
    exact hwf.2.2.2 p a q hp_state ha htransition
  intro r hr
  change r ∈ epsilonClosure A (epsilonClosure A middle) at hr
  change r ∈ epsilonClosure A middle
  exact (mem_epsilonClosure_idempotent
    A hwf middle hmiddle_states r).mp hr

/--
Executing a word from an epsilon-closed list agrees with the
inductive path relation. Every symbol must belong to the alphabet.
-/
theorem mem_foldl_step_iff_path
    (A : ENFA Q α) (hwf : WellFormed A)
    (word : List α)
    (hword : ∀ a, a ∈ word → a ∈ A.alphabet)
    (current : List Q)
    (hcurrent : ∀ q, q ∈ current → q ∈ A.states)
    (hclosed : EpsilonClosed A current)
    (r : Q) :
    r ∈ word.foldl (fun states a => step A states a) current ↔
      ∃ q, q ∈ current ∧ Path A q word r := by
  induction word generalizing current with
  | nil =>
      simp only [List.foldl_nil]
      constructor
      · intro hr
        exact ⟨r, hr, Path.nil r⟩
      · rintro ⟨q, hq, hpath⟩
        have hreach : EpsilonPath A q r :=
          Path.toEpsilonPath hpath rfl
        have hrclosure : r ∈ epsilonClosure A current :=
          (mem_epsilonClosure_iff_epsilonPath
            A hwf current hcurrent r).mpr ⟨q, hq, hreach⟩
        exact hclosed r hrclosure
  | cons a word ih =>
      have ha : a ∈ A.alphabet :=
        hword a (by simp)
      have htail :
          ∀ b, b ∈ word → b ∈ A.alphabet := by
        intro b hb
        exact hword b (List.mem_cons_of_mem a hb)
      have hnext_states :
          ∀ q, q ∈ step A current a → q ∈ A.states :=
        mem_step_subset_states A hwf current hcurrent a ha
      have hnext_closed :
          EpsilonClosed A (step A current a) :=
        step_isClosed A hwf current hcurrent a ha
      change r ∈
        word.foldl (fun states b => step A states b)
          (step A current a) ↔ _
      rw [ih htail (step A current a) hnext_states hnext_closed]
      constructor
      · rintro ⟨s, hs, htail_path⟩
        rcases (mem_step_iff_path
          A hwf current hcurrent a ha s).mp hs with
          ⟨q, hq, hfirst_path⟩
        exact ⟨q, hq, by
          simpa using Path.append hfirst_path htail_path⟩
      · rintro ⟨q, hq, hwhole_path⟩
        rcases Path.split (u := [a]) (v := word)
          hwhole_path rfl with
          ⟨s, hfirst_path, htail_path⟩
        have hs : s ∈ step A current a :=
          (mem_step_iff_path
            A hwf current hcurrent a ha s).mpr
            ⟨q, hq, hfirst_path⟩
        exact ⟨s, hs, htail_path⟩

/--
The states reached by running a word are exactly those reachable
from an initial state by an accepting path labeled with that word.
-/
theorem mem_run_iff_path
    (A : ENFA Q α) (hwf : WellFormed A)
    (word : List α)
    (hword : ∀ a, a ∈ word → a ∈ A.alphabet)
    (r : Q) :
    r ∈ run A word ↔
      ∃ q, q ∈ A.initial ∧ Path A q word r := by
  unfold run
  have hinitial :
      ∀ q, q ∈ A.initial → q ∈ A.states :=
    fun q hq => hwf.1 q hq
  have hclosure_states :
      ∀ q, q ∈ epsilonClosure A A.initial → q ∈ A.states := by
    intro q hq
    exact mem_epsilonClosureFuel_subset_states
      A hwf A.states.length A.initial hinitial q
      (by simpa [epsilonClosure] using hq)
  have hclosed :
      EpsilonClosed A (epsilonClosure A A.initial) :=
    epsilonClosure_isClosed A hwf A.initial hinitial
  rw [mem_foldl_step_iff_path A hwf word hword
      (epsilonClosure A A.initial) hclosure_states hclosed r]
  constructor
  · rintro ⟨p, hp, hpath⟩
    rcases (mem_epsilonClosure_iff_epsilonPath
      A hwf A.initial hinitial p).mp hp with
      ⟨q, hq, hpre⟩
    exact ⟨q, hq, Path.append (EpsilonPath.toEmptyPath hpre) hpath⟩
  · rintro ⟨q, hq, hpath⟩
    rcases Path.split (u := []) (v := word) hpath rfl with
      ⟨p, hpre, htail⟩
    have hp : p ∈ epsilonClosure A A.initial :=
      (mem_epsilonClosure_iff_epsilonPath
        A hwf A.initial hinitial p).mpr
        ⟨q, hq, Path.toEpsilonPath hpre rfl⟩
    exact ⟨p, hp, htail⟩

/--
Boolean acceptance agrees with the existence of a path
from an initial state to an accepting state.
-/
theorem accepts_iff_acceptsPath
    (A : ENFA Q α) (hwf : WellFormed A)
    (word : List α)
    (hword : ∀ a, a ∈ word → a ∈ A.alphabet) :
    accepts A word = true ↔ acceptsPath A word := by
  unfold accepts acceptsPath
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, haccept⟩
    have hr_accepting : r ∈ A.accepting :=
      List.contains_iff_mem.mp haccept
    rcases (mem_run_iff_path A hwf word hword r).mp hr with
      ⟨q, hq, hpath⟩
    exact ⟨q, r, hq, hr_accepting, hpath⟩
  · rintro ⟨q, r, hq, hr, hpath⟩
    have hr_run : r ∈ run A word :=
      (mem_run_iff_path A hwf word hword r).mpr
        ⟨q, hq, hpath⟩
    exact ⟨r, hr_run, List.contains_iff_mem.mpr hr⟩

def exampleENFA : ENFA Nat Bool where
  states := [0, 1, 2, 3, 4]
  alphabet := [true]
  initial := [0]
  accepting := [4]
  epsilon := fun q =>
    if q = 0 then [1]
    else if q = 1 then [0, 2]
    else if q = 3 then [4]
    else []
  transition := fun q a =>
    if q = 2 && a then [3] else []

example : accepts exampleENFA [true] = true := by decide

example : accepts exampleENFA [] = false := by decide

example : epsilonClosure exampleENFA [0] = [0, 1, 2] := by decide
example : acceptsPath exampleENFA [true] := by
  refine ⟨0, 4, ?_, ?_, ?_⟩
  · simp [exampleENFA]
  · simp [exampleENFA]
  · exact Path.epsilon (A := exampleENFA) (q := 0) (q' := 1)
      (r := 4) (word := [true]) (by simp [exampleENFA])
      (Path.epsilon (A := exampleENFA) (q := 1) (q' := 2)
        (r := 4) (word := [true]) (by simp [exampleENFA])
        (Path.symbol (A := exampleENFA) (q := 2) (q' := 3)
          (r := 4) (a := true) (word := [])
          (by simp [exampleENFA])
          (Path.epsilon (A := exampleENFA) (q := 3) (q' := 4)
            (r := 4) (word := []) (by simp [exampleENFA])
            (Path.nil 4))))

theorem exampleENFA_wellFormed : WellFormed exampleENFA := by
  unfold WellFormed
  constructor
  · intro q h
    simp_all [exampleENFA]
  · constructor
    · intro q h
      simp_all [exampleENFA]
    · constructor
      · intro q q' hq hedge
        simp [exampleENFA] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · simp [exampleENFA] at hedge
          subst q'
          simp [exampleENFA]
        · simp [exampleENFA] at hedge
          rcases hedge with h | h
          · subst q'
            simp [exampleENFA]
          · subst q'
            simp [exampleENFA]
        · simp [exampleENFA] at hedge
        · simp [exampleENFA] at hedge
          subst q'
          simp [exampleENFA]
        · simp [exampleENFA] at hedge
      · intro q a q' hq ha hedge
        simp [exampleENFA] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · simp [exampleENFA] at hedge
        · simp [exampleENFA] at hedge
        · simp [exampleENFA] at hedge
          rcases hedge with ⟨ha', hq'⟩
          subst a
          subst q'
          simp [exampleENFA]
        · simp [exampleENFA] at hedge
        · simp [exampleENFA] at hedge
example : 1 ∈ epsilonClosure exampleENFA [0] := by
  apply (mem_epsilonClosure_iff_epsilonPath
    exampleENFA exampleENFA_wellFormed [0]
    (by simp [exampleENFA]) 1).2
  refine ⟨0, by simp, ?_⟩
  exact EpsilonPath.cons (q := 0) (q' := 1) (r := 1)
    (by simp [exampleENFA]) (EpsilonPath.nil 1)

example : 2 ∈ epsilonClosure exampleENFA [0] := by
  apply (mem_epsilonClosure_iff_epsilonPath
    exampleENFA exampleENFA_wellFormed [0]
    (by simp [exampleENFA]) 2).2
  refine ⟨0, by simp, ?_⟩
  exact EpsilonPath.cons (q := 0) (q' := 1) (r := 2)
    (by simp [exampleENFA])
    (EpsilonPath.cons (q := 1) (q' := 2) (r := 2)
      (by simp [exampleENFA]) (EpsilonPath.nil 2))

example : 4 ∉ epsilonClosure exampleENFA [0] := by
  decide

example : epsilonClosure exampleENFA [] = [] := by
  decide


-- Adding starting states cannot remove epsilon-reachable states.
example :
    2 ∈ epsilonClosure exampleENFA [0] →
    2 ∈ epsilonClosure exampleENFA [0, 3] := by
  intro h
  exact mem_epsilonClosure_mono
    exampleENFA exampleENFA_wellFormed
    [0] [0, 3]
    (by simp [exampleENFA])
    (by simp [exampleENFA])
    (by
      intro q hq
      simp at hq
      rcases hq with rfl
      simp)
    2 h

-- Applying epsilon closure twice preserves membership.
example :
    (2 ∈ epsilonClosure exampleENFA
      (epsilonClosure exampleENFA [0])) ↔
    (2 ∈ epsilonClosure exampleENFA [0]) := by
  exact mem_epsilonClosure_idempotent
    exampleENFA exampleENFA_wellFormed [0]
    (by simp [exampleENFA]) 2

end FormalAutomata.Epsilon

