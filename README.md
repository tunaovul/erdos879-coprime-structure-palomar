# Structure of maximum-sum pairwise coprime sets (Erdős #879) in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof of a
structure theorem for the sets in [Erdős problem #879](https://www.erdosproblems.com/879): for all
large $n$, every element of every maximum-sum pairwise coprime subset of $\lbrace 1, \dots, n\rbrace$ has at
most one prime factor $p$ with $p^2 \le n$. Competitive programmers have used this structure since
at least 2016 (Project Euler 355, BZOJ 3308) and have described it as unproved. The first part of
#879 is open, and this entry does not address it.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

Call $S \subseteq \lbrace 1, \dots, n\rbrace$ admissible if any two distinct elements are coprime, and optimal
if it is admissible and no admissible set has a larger sum. `Challenge.lean` imports Mathlib only:

```lean
def IsAdmissible (n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 n ∧ (S : Set ℕ).Pairwise Nat.Coprime

def IsOptimal (n : ℕ) (S : Finset ℕ) : Prop :=
  IsAdmissible n S ∧ ∀ T : Finset ℕ, IsAdmissible n T → T.sum id ≤ S.sum id

theorem Erdos879CoprimeStructure.erdos_879_variants_structure :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, IsOptimal n S →
      ∀ a ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p ≠ r → p ∣ a → r ∣ a →
        ¬ (p ^ 2 ≤ n ∧ r ^ 2 ≤ n)
```

The two definitions (in the namespace `Erdos879CoprimeStructure`) are copied verbatim from Kenta
Kitamura's formal-conjectures
[PR #5302](https://github.com/google-deepmind/formal-conjectures/pull/5302), file
`FormalConjectures/ErdosProblems/879.lean` at commit `da5f6e92`.

- The theorem is about *every* optimal set. Optimal sets exist for every $n$.
- "Small" is $p^2 \le n$ in ℕ, so $p = \sqrt n$ counts as small.
- Two primes above $\sqrt n$, equal or not, have product above $n$, so with the theorem every
  element is $1$, a prime $q > \sqrt n$, a prime power $p^k$ with $p \le \sqrt n$, or $p^k q$
  with $p \le \sqrt n < q$. That the exponent $k$ is also maximal follows from an easy exchange
  argument that is not part of the statement.
- It implies Kitamura's theorem that every element has at most two distinct prime factors for
  large $n$, which answers the second question of #879 in the negative.
- The statement is eventual. The informal argument with explicit prime-counting bounds gives
  $n \ge 150\thinspace 000$, and exact computations suggest every $n \ge 1$; neither is formalized.

## Layout

- `Challenge.lean`: the definitions and the statement above, with `sorry`.
- `Solution.lean`: the same theorem, proved by `Erdos879CoprimeStructure.proof`.
- `Erdos879CoprimeStructure/Statement.lean`: the copied definitions and
  `Erdos879CoprimeStructure.statement`.
- `Erdos879CoprimeStructure/Proof.lean`: the proof (650 lines).
- `Erdos879CoprimeStructure/PNT.lean`: the prime number theorem, vendored from
  [KitaKen1/erdos-879-lean](https://github.com/KitaKen1/erdos-879-lean) (Apache-2.0), which in turn
  vendors part of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
  (about 4,600 lines).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

Fix $n$ and an optimal set $S$.

1. Every prime $\ell \le n$ divides exactly one element of $S$ (otherwise add $\ell$).
2. Exchanges (`exchange`). Removing some elements of $S$ and inserting pairwise coprime numbers
   $\le n$ that are coprime to the rest of $S$ cannot increase the sum. If $a \in S$ and $Q$ is a
   prime above $\sqrt n$ that is itself in $S$ (a *free* prime), then (X1) $dQ + c \le a + Q$ for
   $d = p^E$, $p \mid a$, $dQ \le n$, and $c \le n$ built from the other prime factors of $a$;
   (X2) $dQ + d'Q' \le a + Q + Q'$ for two such pairs with $Q \ne Q'$; (X3) $a \ne pr$ for small
   primes $p \ne r$, since $p^2 + r^2 > pr$.
3. Free primes in a window (`window_free`). For $p \mid a$ and $d \ge p$, a prime
   $Q \in (\lambda n/d, n/d]$ that is not free lies in an element $Qm$ of $S$ whose least prime
   factor $\ell$ satisfies $\ell < d/\lambda$ and $\ell \nmid a$, and $Q \mapsto \ell$ is
   injective. So the window has at least $\pi(n/d) - \pi(\lambda n/d) - \pi(d/\lambda)$ free
   primes, one more if a second prime $r \le d$ divides $a$.
4. The theorem for $n \ge 115\thinspace 248$, given two supply inequalities of this form with
   $(\lambda, \kappa) = (5/9, 1/6)$ and $(12/13, 1/48)$ (`struct_of_supply`). Suppose $a \in S$
   has two small prime factors; let $p$ be its least prime factor and $r$ its largest small prime
   factor. If $r^2 \le n/6$, two free primes contradict (X2). If $r^2 > n/6$ and $p^2 \le n/48$
   (or $p \le 7$), one free prime contradicts (X1) with $c = r^2$, because
   $\tfrac{120}{143} + \tfrac16 > 1$. Otherwise $p \ge 11$ and $p^2 > n/48$, so $a = pr$ by size,
   contradicting (X3).
5. Supply (`supply_eventually`). By the prime number theorem (`pi_alt` in `PNT.lean`),
   $\pi(y) - \pi(\lambda y) - \pi(\mu y) \to \infty$ whenever $\lambda + \mu < 1$, so both supply
   inequalities hold for all large $n$.

This repository is a port of [erdos879-coprime-structure-lean](https://github.com/tunaovul/erdos879-coprime-structure-lean) (Lean v4.33.1, built
against formal-conjectures) to Lean v4.35.0, Mathlib `v4.35.0` alone, and the module system. The
mathematical argument is unchanged. The changes are:

- `IsAdmissible` and `IsOptimal` are in `Erdos879CoprimeStructure/Statement.lean`, which imports
  Mathlib instead of formal-conjectures' utilities.
- The namespace is `Erdos879CoprimeStructure`.
- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`. `PNT.lean` uses Kitamura's original `ite_eq_left hb`, which the
  v4.33.1 version had renamed. The text of the proof is otherwise unchanged. It builds on Mathlib
  `v4.35.0` without edits.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`lake comparator` accepts the solution with Lean's kernel and the bundled nanoda and con-ron
kernels, and the theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`.

## What is new

A literature search on 2026-12-16 (OEIS, Chinese and English competitive-programming write-ups,
arXiv, OpenAlex, hexagonmath.org, GitHub code and issues, the erdosproblems.com forum, MathWorld,
zbMATH) gave the following picture.

- **Stated without proof.** The structure is the key step of the min-cost-flow solution of
  BZOJ 3308 (the same problem as Project Euler 355, $n = 200\thinspace 000$). It is stated without proof
  in a 2016 write-up ([DaD3zZ-Beyonder](https://www.cnblogs.com/DaD3zZ-Beyonder/p/5389347.html)),
  called unproved in 2018 ([huyufeifei](https://www.cnblogs.com/huyufeifei/p/10103033.html):
  "证明还不知道", proof not yet known) and in 2021
  ([Shawk](https://www.cnblogs.com/shawk/p/14420282.html)), and asserted without proof in the
  C++ program attached to [OEIS A186736](https://oeis.org/A186736) (2026). These algorithms only
  need that *some* optimal set has this shape, for $n \le 2 \cdot 10^5$.
- **Weaker results.** Kitamura ([KitaKen1/erdos-879-lean](https://github.com/KitaKen1/erdos-879-lean),
  2026-09) proved in Lean that every element has at most two distinct prime factors for large
  $n$. His argument rules out two small prime factors only when both are at most $\sqrt n/16$.
  X. Wang (manuscript, 2026-11) proves at most 14 distinct prime factors for every $n$ and leaves
  the case of two primes near $\sqrt n$ open.
- **Not needed elsewhere.** Recent work on the first question of #879 proves no structure
  theorem: Chen's preprint (hexagonmath.org 2612.00363, 2026-12) says its results need none, and
  a 2026-11 preprint with a Lean development by the GitHub user 0143g does not consider the
  second question.

We found no proof of the theorem. As far as we know, this is its first proof, and so also its
first Lean proof. We could not read the Project Euler 355 solution forum, some Codeforces editorials, or the
original papers of Erdős and van Lint (1983) and Erdős (1984, 1998). Earlier references and
corrections are welcome.

## Provenance and AI use

The informal proof was written by an AI agent (Claude Fable 5.2) from a one-page brief on #879
that summarised the public work, including Kitamura's, and was refereed by a separate session.
The Lean proof was written by an AI agent (Claude Fable 5.2) from the refereed argument, on top of
Kitamura's port of the prime number theorem. Claude Opus 5.5 made this port. All agents ran in
Claude Code, inside a research harness with a locked statement, kernel-checked verification and
standard axioms only. No human wrote the mathematics or the Lean proof. The human maintainer chose
the problem and approved the formal statement before any proving. See `formalization.yaml` for
details.

## References

- P. Erdős, *On two unconventional number theoretic functions…*, Calcutta Math. Soc. Jubilee
  Volume (1984), 113–121 (reference [Er84e] of erdosproblems.com/879).
- P. Erdős and J. H. van Lint, solution to Problem 623, Nieuw Arch. Wisk. (4) 1 (1983), 81–82.
- [Erdős problem #879](https://www.erdosproblems.com/879), [OEIS A186736](https://oeis.org/A186736),
  [Project Euler 355](https://projecteuler.net/problem=355).

## Licence

Apache-2.0 (`LICENSE`). `Erdos879CoprimeStructure/PNT.lean` is vendored from
[KitaKen1/erdos-879-lean](https://github.com/KitaKen1/erdos-879-lean) at commit `e5356c55`
(Apache-2.0; its licence text is in `Erdos879CoprimeStructure/PNT.LICENSE`). That file in turn
vendors part of PrimeNumberTheoremAnd (Apache-2.0, copyright its authors), and its header lists
the changes made here. The definitions `IsAdmissible` and `IsOptimal` come from formal-conjectures
PR #5302 (Apache-2.0).
