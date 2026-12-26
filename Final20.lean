import Assembly20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem absoluteNoRoots (no : ¬hasRoots K p) :
    ∀ n, 3≤n → ∀ χ : Fin n → AbsoluteGaloisGroup K → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  classical
  obtain ⟨F,_,absent,transport,proved⟩ := PhaseNineteen.noRootsModel no
  let e := PhaseSeventeen.choices F.1
  exact transport.mpr (absoluteFromSeparation (K:=F) e absent (proved e).2)

/-- Theorem 1.1. Every defined scalar Massey product of length at least three
over the absolute Galois group of a number field contains zero. -/
theorem theorem_1_1 (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    ∀ n, 3≤n → ∀ χ : Fin n → AbsoluteGaloisGroup K → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  classical
  by_cases roots : hasRoots K p
  · exact PhaseEighteen.absoluteWithRoots roots
  · exact absoluteNoRoots roots
end
end PhaseTwenty

set_option pp.all true in
#check @PhaseTwenty.theorem_1_1
#print PhaseTwenty.theorem_1_1
#check @PhaseTwenty.absoluteNoRoots
#print axioms PhaseTwenty.absoluteNoRoots
#check @PhaseTwenty.theorem_1_1
#print axioms PhaseTwenty.theorem_1_1
