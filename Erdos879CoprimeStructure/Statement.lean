module

public import Mathlib

/-!
# Structure of maximum-sum pairwise coprime sets (Erdős #879): the statement

Call `S ⊆ {1, …, n}` admissible if distinct elements are coprime, and optimal if it is admissible
with maximal sum. For all large `n`, in every optimal set, no element is divisible by two
distinct primes `p ≠ r` with `p² ≤ n` and `r² ≤ n`. Hence every element is 1, a prime `q > √n`,
a prime power, or `p^k·q` with `p ≤ √n < q`. This structure is used in competitive programming
(Project Euler 355, BZOJ 3308), where it is stated without proof. It strengthens Kitamura's
theorem that every element has at most two distinct prime factors (formal-conjectures PR #5302),
which already answers the second question of Erdős #879 in the negative.

`IsAdmissible` and `IsOptimal` are copied verbatim from formal-conjectures PR #5302 (Kenta
Kitamura), file `FormalConjectures/ErdosProblems/879.lean` at PR head
da5f6e92971fe4bea882aac7c046e7886f6b0c55, and placed in this namespace so that a later merge of
that file cannot clash with them. formal-conjectures has no `879.lean` at the pinned commit
54914c8e4fcb429392af49d784274db329ae9feb.

This development imports Mathlib only.

Edge cases: optimal sets exist for every `n` (there are finitely many admissible sets). For
`n < 9` no integer up to `n` has two prime factors with square at most `n`. The statement is
about every optimal set, not only some optimal set. It is eventual; computations suggest it holds
for every `n ≥ 1`, which is not claimed here.
-/

@[expose] public section

open Filter

namespace Erdos879CoprimeStructure

/-- An admissible subset of $\{1, \ldots, n\}$: distinct members are pairwise coprime.
(Verbatim from formal-conjectures PR #5302 @ da5f6e92.) -/
def IsAdmissible (n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 n ∧ (S : Set ℕ).Pairwise Nat.Coprime

/-- An admissible set whose sum is maximal among all admissible sets for $n$.
(Verbatim from formal-conjectures PR #5302 @ da5f6e92.) -/
def IsOptimal (n : ℕ) (S : Finset ℕ) : Prop :=
  IsAdmissible n S ∧ ∀ T : Finset ℕ, IsAdmissible n T → T.sum id ≤ S.sum id

/-- For all large `n`, every element of every maximum-sum pairwise
coprime subset of `{1, …, n}` is divisible by at most one prime `p` with `p² ≤ n`. -/
def statement : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, IsOptimal n S →
    ∀ a ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p ≠ r → p ∣ a → r ∣ a →
      ¬ (p ^ 2 ≤ n ∧ r ^ 2 ≤ n)

end Erdos879CoprimeStructure
