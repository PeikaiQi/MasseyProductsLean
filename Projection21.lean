import Degree21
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

open GroundTheory.Global GroundTheory.LocalField GroundTheory.LocalField.Abstract
open IsDedekindDomain PhaseTwenty
theorem localProjection (E : Stage) {B : Finset (Places K)}
    (hu : GroundTheory.ProfCoh.IsUnramifiedOutside (↑B) E.toIntermediateField)
    (v : Places K) (vb : v∉B) (z : AbsoluteGaloisGroup (v.adicCompletion K))
    (deg : degreeMap (v.adicCompletion K) z=Multiplicative.ofAdd 1) :
    finiteProj E (absoluteGaloisGroupMap (τ v) z) = finiteProj E (frobAbs τ v) := by
  apply (supportIff E B).mp hu
  let F := v.adicCompletion K
  change localToGaloisGroupS K B v (τ v) z = localToGaloisGroupS K B v (τ v) (frob F)
  apply inv_mul_eq_one.mp
  rw [← map_inv,← map_mul]
  apply localToGaloisGroupS_eq_one_of_mem_inertia K vb
  have e : (degreeMap F).ker = inertia F := ker_unramifiedDegree
  rw [← e]
  change degreeMap F (z⁻¹ * frob F) = 1
  rw [map_mul,map_inv,deg,degreeFrob,inv_mul_cancel]

theorem underSplit (L : Stage) {M : IntermediateField K Ω} [FiniteDimensional K M]
    [NumberField M] (le : L.toIntermediateField ≤ M)
    {B : Finset (Places K)} (hu : GroundTheory.ProfCoh.IsUnramifiedOutside (↑B) L.toIntermediateField)
    (w : Places M) (v : Places K) [w.asIdeal.LiesOver v.asIdeal]
    (one : w.asIdeal.inertiaDeg (𝓞 K)=1) (vb : v∉B) : SplitsCompletely L v := by
  letI : Algebra L M := (IntermediateField.inclusion le).toAlgebra
  haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let t := GroundTheory.ProfCoh.underPlace (F:=L) w
  haveI : t.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.tower_bot w.asIdeal t.asIdeal v.asIdeal
  apply (splitsCompletely_iff_of_isGalois (L:=L) (K:=K) v t).mpr
  refine ⟨Algebra.isUnramifiedAt_iff_of_isDedekindDomain.mp (hu v vb _ inferInstance inferInstance),?_⟩
  rw [Ideal.inertiaDeg_tower (R:=𝓞 K) t.asIdeal w.asIdeal] at one
  exact Nat.dvd_one.mp ⟨_,one.symm⟩
end
end MasseyProducts
#check @MasseyProducts.localProjection
#print axioms MasseyProducts.localProjection
#check @MasseyProducts.underSplit
#print axioms MasseyProducts.underSplit
