module

public import Erdos879CoprimeStructure

/-!
# Structure of maximum-sum pairwise coprime sets (Erdős #879): proof

The proof development is in `Erdos879CoprimeStructure/`, and `Erdos879CoprimeStructure/Proof.lean`
proves `Erdos879CoprimeStructure.proof : Erdos879CoprimeStructure.statement`. The type of
`Erdos879CoprimeStructure.erdos_879_variants_structure` below is the proposition
`Erdos879CoprimeStructure.statement` (`Erdos879CoprimeStructure/Statement.lean`), so the proof is
that theorem. `IsAdmissible` and `IsOptimal`, copied from formal-conjectures PR #5302, are in
`Erdos879CoprimeStructure/Statement.lean`. The prime number theorem used by the proof is vendored
in `Erdos879CoprimeStructure/PNT.lean`.

Comparator checks that `Erdos879CoprimeStructure.erdos_879_variants_structure` has the same type
here as in `Challenge.lean`, that the definitions it uses agree, and that the proof uses only
`propext`, `Classical.choice` and `Quot.sound`.
-/

public section

open Filter

namespace Erdos879CoprimeStructure

/-- **Structure of maximum-sum pairwise coprime sets.** See `Challenge.lean`. -/
theorem erdos_879_variants_structure :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, IsOptimal n S →
      ∀ a ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p ≠ r → p ∣ a → r ∣ a →
        ¬ (p ^ 2 ≤ n ∧ r ^ 2 ≤ n) :=
  proof

end Erdos879CoprimeStructure
