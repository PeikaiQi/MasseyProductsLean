import Sparse21
import Rank21
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
open MasseyResearch PhaseSeventeen NumberField
namespace MasseyProducts
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => Multiplicative (ZMod p)

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => SeparableClosure K
local notation "Stage" => MasseyResearch.fieldStage K
variable (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

open GroundTheory.Global PhaseSixteen
theorem theorem1_5 (roots : hasRoots K p) (S : Set (Places K)) (base : ↑(primesOverP K p) ⊆ S)
    {δ : ℝ} (hd : S.HasDirichletDensity δ) (high : 1-((p:ℝ)-1)/p^2<δ) :
    property13 τ p S ∧
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  classical
  have h := (property13_iff (p:=p) τ base).mpr (densityRank τ hd high)
  exact ⟨h,propertyVanishing τ roots S base h⟩

theorem corollary10_3 (roots : hasRoots K p) (T : Finset (Places K)) :
    ∃ S : Set (Places K), (T:Set _) ⊆ S ∧ ↑(primesOverP K p) ⊆ S ∧
      S.HasDirichletDensity 0 ∧ fullFrob τ p S ∧
      ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  classical
  obtain ⟨S,h⟩ := sparseFull τ p
  obtain ⟨d,f⟩ := h (T ∪ primesOverP K p)
  have b : (primesOverP K p : Set _) ⊆ S ∪ (↑(T ∪ primesOverP K p) : Set _) :=
    fun _ hv => Or.inr (Finset.mem_union_right _ hv)
  exact ⟨_,fun _ hv => Or.inr (Finset.mem_union_left _ hv),b,d,f,corollary9_3 τ roots _ b f⟩

theorem primeToP (L : Stage) (hp : ¬p ∣ Module.finrank K L) :
    fullFrob τ p {v : Places K | SplitsCompletely L v} ∧
    {v : Places K | SplitsCompletely L v}.HasDirichletDensity (1/(Module.finrank K L:ℝ)) ∧
    (hasRoots K p → ∀ S : Set (Places K), ↑(primesOverP K p) ⊆ S →
    {v : Places K | SplitsCompletely L v} ⊆ S →
    ∀ n,3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ) :=
  proposition10_1 τ L (coprimeMaximalPIntersection L hp)
end
end MasseyProducts
#check @MasseyProducts.theorem1_5
#print axioms MasseyProducts.theorem1_5
#check @MasseyProducts.corollary10_3
#print axioms MasseyProducts.corollary10_3
#check @MasseyProducts.primeToP
#print axioms MasseyProducts.primeToP
