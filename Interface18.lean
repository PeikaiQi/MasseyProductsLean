import Cartier18
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
open TauCeti.RestrictedRamification PhaseSixteen PhaseSeventeen

variable {K : Type} [Field K] [NumberField K] [DecidableEq (Places K)] {p : ℕ} [Fact p.Prime]

theorem absoluteTwo :
    ∀ n, 3≤n → ∀ χ : Fin n → AbsoluteGaloisGroup K → ZMod 2, MasseyDefined χ → MasseyContainsZero χ :=
  PhaseEighteen.absoluteWithRoots ⟨-1, IsPrimitiveRoot.neg_one 0 (by decide)⟩

theorem theoremB (roots : hasRoots K p) :
    (∀ S : Set (Places K), ↑(primesOverP K p) ⊆ S →
      ∀ δ : ℝ, S.HasDirichletDensity δ → 1-((p:ℝ)-1)/p^2<δ →
      ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ) ∧
    (∀ T : Finset (Places K), ∃ S : Set (Places K), (T:Set _) ⊆ S ∧ ↑(primesOverP K p) ⊆ S ∧ S.HasDirichletDensity 0 ∧
      ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ) :=
  ⟨fun S h _ d t => PhaseEighteen.manuscriptDensity roots S h d t,PhaseEighteen.sparseVanishing roots⟩

theorem finiteAndReal {F : FiniteSubfield} [DecidableEq (Places F.1)] (e : placeEmbeddings F.1)
    (h : hasRoots F.1 p) (B A : Finset (Places F.1)) (cov : primesOverP F.1 p ⊆ B) (dis : Disjoint B A) :
    finiteOrthogonality (p:=p) e B A :=
  (allStages e h).1 B A cov dis

theorem prefixAll {F : FiniteSubfield} [DecidableEq (Places F.1)] (e : placeEmbeddings F.1)
    (h : hasRoots F.1 p) (V : Finset (Places F.1)) (cov : primesOverP F.1 p ⊆ V)
    {n : ℕ} (hn : 3≤n) {χ : Fin n → GalS F.1 V → ZMod p} (D : DefiningSystem (GalS F.1 V) (ZMod p) n χ) :
    prefixGlobalPairing e (↑V) D hn :=
  (allStages e h).2 V cov n hn χ D

end
end PhaseEighteen

#check @PhaseEighteen.absoluteTwo
#print axioms PhaseEighteen.absoluteTwo
#check @PhaseEighteen.theoremB
#print axioms PhaseEighteen.theoremB
#check @PhaseEighteen.finiteAndReal
#print axioms PhaseEighteen.finiteAndReal
#check @PhaseEighteen.prefixAll
#print axioms PhaseEighteen.prefixAll
#check @PhaseFifteen.evenArithmetic
#print axioms PhaseFifteen.evenArithmetic
#check @PhaseTwelve.evenSha
#print axioms PhaseTwelve.evenSha
#check @PhaseTwelve.evenExact
#print axioms PhaseTwelve.evenExact
#check @PhaseTwelve.realAdjoint
#print axioms PhaseTwelve.realAdjoint
#check @PhaseThirteen.realPerfect
#print axioms PhaseThirteen.realPerfect
#check @PhaseThirteen.modifiedImage
#print axioms PhaseThirteen.modifiedImage
#check @GroundTheory.ProfCoh.gsRealInvRootsQZ_apply
#print axioms GroundTheory.ProfCoh.gsRealInvRootsQZ_apply
#check @GroundTheory.ProfCoh.ptTHatMk_eq_zero_iff
#print axioms GroundTheory.ProfCoh.ptTHatMk_eq_zero_iff
#check @GroundTheory.ProfCoh.H0Iso_hom_normClass
#print axioms GroundTheory.ProfCoh.H0Iso_hom_normClass
#check @GroundTheory.ProfCoh.ptTLocalHatDualMap_hatMk
#print axioms GroundTheory.ProfCoh.ptTLocalHatDualMap_hatMk
#check @PhaseSixteen.fixedBound
#print axioms PhaseSixteen.fixedBound
#check @PhaseSixteen.boundedCommon
#print axioms PhaseSixteen.boundedCommon
#check @PhaseSixteen.lineBound
#print axioms PhaseSixteen.lineBound
#check @MasseyResearch.reducedStages
#print axioms MasseyResearch.reducedStages
#check @MasseyResearch.stageGlobalInputs
#print axioms MasseyResearch.stageGlobalInputs
#check @MasseyResearch.classicalPartTwo
#print axioms MasseyResearch.classicalPartTwo
#check @MasseyResearch.quantitativeStatement
#print axioms MasseyResearch.quantitativeStatement
#check @MasseyResearch.rankTwoConditions
#print axioms MasseyResearch.rankTwoConditions
