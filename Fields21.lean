import Coord21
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

def frobAbs (v : Places K) : AbsoluteGaloisGroup K :=
  absoluteGaloisGroupMap (τ v) (frob (v.adicCompletion K))
def atPrime (E : Stage) (v : Places K) :=
  GroundTheory.ProfCoh.IsUnramifiedOutside ({v}ᶜ : Set (Places K)) E.toIntermediateField
def property13 (p : ℕ) (S : Set (Places K)) : Prop :=
  ∀ E : Stage, rankLE p (E ≃ₐ[K] E) →
    (∃ B : Finset (Places K), ↑B ⊆ S ∧ GroundTheory.ProfCoh.IsUnramifiedOutside (↑B) E.toIntermediateField) →
    ∀ C : Subgroup (E ≃ₐ[K] E), Nat.card C=p →
      {v : Places K | v∈S ∧ atPrime E v ∧ Subgroup.zpowers (finiteProj E (frobAbs τ v))=C}.Infinite

theorem supportIff (E : Stage) (B : Finset (Places K)) :
    GroundTheory.ProfCoh.IsUnramifiedOutside (↑B) E.toIntermediateField ↔
    ∀ g h,stageProj B g = stageProj B h → finiteProj E g=finiteProj E h := by
  rw [GroundTheory.ProfCoh.isUnramifiedOutside_iff_le_maxUnramifiedOutside]
  change E.toIntermediateField ≤ unramifiedStage B ↔ _
  rw [← InfiniteGalois.fixedField_fixingSubgroup (unramifiedStage B),IntermediateField.le_iff_le,
    ← IntermediateField.restrictNormalHom_ker]
  constructor
  · intro sub g h eq
    apply (equalOnFinite E g h).mpr
    apply sub
    change stageProj B (g⁻¹*h)=1
    rw [map_mul,map_inv,eq,inv_mul_cancel]
  · intro same g hg
    change stageProj B g=1 at hg
    have t := (equalOnFinite E 1 g).mp (same _ _ ((map_one _).trans hg.symm))
    simpa using t

theorem fieldRestriction (E : Stage) (B : Finset (Places K))
    (h : GroundTheory.ProfCoh.IsUnramifiedOutside (↑B) E.toIntermediateField) :
    ∃ r : GalS K B →ₜ* (E ≃ₐ[K] E), Function.Surjective r ∧ ∀ g, r (stageProj B g)=finiteProj E g := by
  have sur : Function.Surjective (stageProj B) := (restrictionQuotient K _).surjective
  obtain ⟨f,cf,hf⟩ := continuousDescent (q:=stageProj B) (f:=finiteProj E) (stageProj B).continuous sur (finiteProj E).continuous ((supportIff E B).mp h)
  have mul (g k) : f (g*k)=f g*f k := by
    obtain ⟨x,rfl⟩ := sur g
    obtain ⟨y,rfl⟩ := sur k
    rw [← map_mul,hf,hf,hf,map_mul]
  refine ⟨⟨MonoidHom.mk' f mul,cf⟩,?_,hf⟩
  intro x
  obtain ⟨g,hg⟩ := finiteGaloisProjectionSurjective K E.toIntermediateField x
  exact ⟨stageProj B g,(hf g).trans hg⟩

theorem fieldHit {S : Set (Places K)} (B : Finset (Places K))
    (D : conditionDOne (p:=p) τ S B ∧ conditionDTwo (p:=p) τ S B)
    (E : Stage) (hr : rankLE p (E ≃ₐ[K] E))
    (hu : GroundTheory.ProfCoh.IsUnramifiedOutside (↑B) E.toIntermediateField)
    (C : Subgroup (E ≃ₐ[K] E)) (hc : Nat.card C=p) :
    {v : Places K | v∈S ∧ atPrime E v ∧ Subgroup.zpowers (finiteProj E (frobAbs τ v))=C}.Infinite := by
  obtain ⟨r,sur,back⟩ := fieldRestriction E B hu
  apply (allLines τ S D r sur hr C hc).mono
  rintro v ⟨sv,hv,eq⟩
  refine ⟨sv,?_,(congrArg Subgroup.zpowers (back (frobAbs τ v)).symm).trans eq⟩
  intro w hw
  have same : w=v := by simpa using hw
  exact hu w (same.symm ▸ hv)
end
end MasseyProducts
#check @MasseyProducts.frobAbs
#print axioms MasseyProducts.frobAbs
#check @MasseyProducts.atPrime
#print axioms MasseyProducts.atPrime
#check @MasseyProducts.property13
#print axioms MasseyProducts.property13
#check @MasseyProducts.supportIff
#print axioms MasseyProducts.supportIff
#check @MasseyProducts.fieldRestriction
#print axioms MasseyProducts.fieldRestriction
#check @MasseyProducts.fieldHit
#print axioms MasseyProducts.fieldHit
