/-
`IsAdmissible` and `IsOptimal` below are copied verbatim from formal-conjectures PR #5302
(Kenta Kitamura), file `FormalConjectures/ErdosProblems/879.lean` at PR head
da5f6e92971fe4bea882aac7c046e7886f6b0c55 (Apache License 2.0), and placed in the namespace
`Erdos879CoprimeStructure`.
-/
module

public import Mathlib

/-!
# Structure of maximum-sum pairwise coprime sets (Erdős Problem #879): statement

Call `S ⊆ {1, …, n}` admissible if any two distinct elements are coprime, and optimal if it is
admissible with maximal sum. Erdős Problem #879 asks, in its second part, whether for every
`k ≥ 2` and all large `n` the optimal set contains an integer with at least `k` distinct prime
factors. Kitamura (formal-conjectures PR #5302) proved in Lean that for all large `n` every element
of every optimal set has at most two distinct prime factors, which answers this in the negative.
This statement is stronger:

* `Erdos879CoprimeStructure.erdos_879_variants_structure`: for all large `n`, no element of an
  optimal set is divisible by two distinct primes `p ≠ r` with `p² ≤ n` and `r² ≤ n`.

Hence every element is 1, a prime `q > √n`, a prime power, or `p^k·q` with `p ≤ √n < q`, the
shape used without proof in competitive programming (Project Euler 355, BZOJ 3308).

## Conventions

* `IsAdmissible n S` is `S ⊆ Finset.Icc 1 n` and `S` pairwise coprime on distinct elements, and
  `IsOptimal n S` adds that no admissible set has a larger sum, exactly as in formal-conjectures
  PR #5302. formal-conjectures has no merged `879.lean` at commit 54914c8e. The definitions are
  restated here because a Challenge may import only Mathlib. Comparator checks that they are the
  same terms as the copies used by the proof.
* "Small" means `p ^ 2 ≤ n`, in ℕ, without square roots, so `p = √n` counts as small.
* The theorem is about every optimal set, not only some optimal set. Optimal sets exist for
  every `n`. It is eventual (`∀ᶠ n in atTop`); for `n < 9` it holds trivially.
* Written with `∀ᶠ`, `∀` and `→`, the type is the proposition `Erdos879CoprimeStructure.statement`
  in `Erdos879CoprimeStructure/Statement.lean`, which the proof development proves.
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

/-- **Structure of maximum-sum pairwise coprime sets.** For all large `n`, every element of every
maximum-sum pairwise coprime subset of `{1, …, n}` is divisible by at most one prime `p` with
`p² ≤ n`. -/
theorem erdos_879_variants_structure :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, IsOptimal n S →
      ∀ a ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p ≠ r → p ∣ a → r ∣ a →
        ¬ (p ^ 2 ≤ n ∧ r ^ 2 ≤ n) := by
  sorry

end Erdos879CoprimeStructure
