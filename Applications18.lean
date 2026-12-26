import Main18
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
open TauCeti.RestrictedRamification PhaseSixteen PhaseSeventeen
open Filter GroundTheory.Global.IdeleGroup
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
theorem manuscriptDensity [DecidableEq (Places K)] (roots : hasRoots K p)
    (S : Set (Places K)) (base : ↑(primesOverP K p) ⊆ S)
    {δ : ℝ} (hd : S.HasDirichletDensity δ) (high : 1-((p:ℝ)-1)/p^2<δ) :
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ :=
  PhaseEighteen.theorem14 roots (fun v => choices K (.inl v)) S base (densityRank _ hd high)

theorem sparseVanishing [DecidableEq (Places K)]
    (roots : hasRoots K p) (T : Finset (Places K)) :
    ∃ S : Set (Places K), (T:Set _) ⊆ S ∧ ↑(primesOverP K p) ⊆ S ∧ S.HasDirichletDensity 0 ∧
      ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  obtain ⟨S,h,d,r⟩ := sparseRank (p:=p) (fun v => choices K (.inl v)) (T ∪ primesOverP K p)
  have above : (primesOverP K p:Set _)⊆S := fun _ hv => h (Finset.mem_union_right _ hv)
  exact ⟨S,fun _ hv => h (Finset.mem_union_left _ hv),above,d,PhaseEighteen.theorem14 roots _ S above r⟩

section
variable (L : fieldStage K) (dis : L.toIntermediateField ⊓ maximalPExtension K p = ⊥)
include dis in
theorem splittingVanishing [DecidableEq (Places K)] (roots : hasRoots K p)
    (S : Set (Places K)) (base : ↑(primesOverP K p) ⊆ S)
    (contain : {v : Places K | SplitsCompletely L v} ⊆ S) :
    {v : Places K | SplitsCompletely L v}.HasDirichletDensity (1/(Module.finrank K L:ℝ)) ∧
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ :=
  ⟨hasDirichletDensity_setOf_splitsCompletely K L,
    PhaseEighteen.theorem14 roots _ S base (splitDetection L dis (choices K) S contain)⟩
end

theorem primeToPSplitting [DecidableEq (Places K)] (roots : hasRoots K p)
    (L : fieldStage K) (hp : ¬p ∣ Module.finrank K L)
    (S : Set (Places K)) (base : ↑(primesOverP K p) ⊆ S)
    (contain : {v : Places K | SplitsCompletely L v} ⊆ S) :
    logDirichletDensity {v : Places K | SplitsCompletely L v} (1/(Module.finrank K L:ℝ)) ∧
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  obtain ⟨d,van⟩ := PhaseEighteen.splittingVanishing L (coprimeMaximalPIntersection L hp) roots S base contain
  exact ⟨(densityEquivalence _ _).mp d,van⟩

end
end PhaseEighteen

#check @PhaseEighteen.manuscriptDensity
#print axioms PhaseEighteen.manuscriptDensity
#check @PhaseEighteen.sparseVanishing
#print axioms PhaseEighteen.sparseVanishing
#check @PhaseEighteen.splittingVanishing
#print axioms PhaseEighteen.splittingVanishing
#check @PhaseEighteen.primeToPSplitting
#print axioms PhaseEighteen.primeToPSplitting
