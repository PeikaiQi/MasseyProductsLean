import Canonical21
import Challenge

open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
open MasseyResearch NumberField PhaseSixteen GroundTheory.Global
namespace Solution

theorem unrestricted : Challenge.Absolute := PhaseTwenty.theorem_1_1

variable (K : Type) [Field K] [NumberField K] [DecidableEq (Places K)] (p : ℕ) [Fact p.Prime]

theorem theoremA : Challenge.Uniform K p := PhaseEighteen.theoremA

theorem theorem1_4 : Challenge.Restricted K p := PhaseEighteen.theorem14

theorem theorem9_4_and_remark9_5 : Challenge.Quantitative K p := by
  intro roots τ S base rank B above sub
  exact ⟨PhaseEighteen.theorem94 τ S roots base rank B above sub,
    PhaseEighteen.bounds roots τ S rank B above sub⟩

theorem theoremB (roots : hasRoots K p) :
    (∀ S : Set (Places K), ↑(primesOverP K p) ⊆ S →
      ∀ δ : ℝ, S.HasDirichletDensity δ → 1-((p:ℝ)-1)/p^2<δ →
      Challenge.Vanishes p (GalS K S)) ∧
    (∀ T : Finset (Places K), ∃ S : Set (Places K), (T:Set _) ⊆ S ∧ ↑(primesOverP K p) ⊆ S ∧
      S.HasDirichletDensity 0 ∧ Challenge.Vanishes p (GalS K S)) :=
  PhaseEighteen.theoremB roots
end Solution
#check @Solution.unrestricted
#print axioms Solution.unrestricted
#check @Solution.theoremA
#print axioms Solution.theoremA
#check @Solution.theorem1_4
#print axioms Solution.theorem1_4
#check @Solution.theorem9_4_and_remark9_5
#print axioms Solution.theorem9_4_and_remark9_5
#check @Solution.theoremB
#print axioms Solution.theoremB
