import Splitting21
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
theorem stagesCountable (K : Type) [Field K] [NumberField K] : Countable (MasseyResearch.fieldStage K) := by
  classical
  haveI : Countable K := Set.countable_univ_iff.mp
    ((Algebraic.countable ℚ K).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  haveI : Countable (SeparableClosure K) := Set.countable_univ_iff.mp
    ((Algebraic.countable K (SeparableClosure K)).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  have fg (E : MasseyResearch.fieldStage K) :
      ∃ s : Finset (SeparableClosure K), Submodule.span K (↑s : Set _) = E.toIntermediateField.toSubalgebra.toSubmodule :=
    (Module.Finite.iff_fg).mp (inferInstance : Module.Finite K E)
  choose s hs using fg
  apply Function.Injective.countable (f:=s)
  intro E F eq
  have h := (hs E).symm.trans (eq.symm ▸ hs F)
  apply le_antisymm
  · intro x hx; exact (show x ∈ F.toIntermediateField.toSubalgebra.toSubmodule by rw [← h];exact hx)
  · intro x hx; exact (show x ∈ E.toIntermediateField.toSubalgebra.toSubmodule by rw [h];exact hx)

theorem sparseFull (p : ℕ) [Fact p.Prime] :
    ∃ S : Set (Places K), ∀ T : Finset (Places K),
      (S ∪ (T:Set _)).HasDirichletDensity 0 ∧ fullFrob τ p (S ∪ (T:Set _)) := by
  classical
  letI : Countable Stage := stagesCountable K
  let I := Σ E : {E : Stage // IsPGroup p (E ≃ₐ[K] E)}, (E.val ≃ₐ[K] E.val)
  have full : fullFrob τ p {v : Places K | SplitsCompletely (⊥ : Stage) v} :=
    splitFull τ ⊥ (by change (⊥ : IntermediateField K Ω) ⊓ _ = _;exact bot_inf_eq _)
  let J : Option I → Set (Places K)
    | none => Set.univ
    | some ⟨E,x⟩ => {v | atPrime E.val v ∧ IsConj (finiteProj E.val (frobAbs τ v)) x}
  have inf (i) : (J i).Infinite := by
    rcases i with _|⟨E,x⟩
    · exact (simultaneousFrob (p:=p) τ ∅ 0 0 1).mono (Set.subset_univ _)
    · exact (full _ E.property x).mono fun _ h => h.2
  obtain ⟨w,m,g,h⟩ := sparsePrimeSelection J inf
  have inj : Function.Injective w := fun _ _ e => m.injective (congrArg primeNorm e)
  refine ⟨Set.range w,fun T => ⟨sparseDensityZero w inj g T,?_⟩⟩
  intro E he x
  exact (h (some ⟨⟨E,he⟩,x⟩)).mono fun _ z => ⟨Or.inl z.1,z.2⟩
end
end MasseyProducts
#check @MasseyProducts.stagesCountable
#print axioms MasseyProducts.stagesCountable
#check @MasseyProducts.sparseFull
#print axioms MasseyProducts.sparseFull
