import Restrict20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem splittingRestriction (E : fieldStage K) :
    ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure E, ∀ g : AbsoluteGaloisGroup K,
      (∃ u,absoluteGaloisGroupMap τ u=g) ↔ finiteProj E g=1 := by
  let S := SeparableClosure K
  haveI : IsAlgClosure E S := ⟨inferInstance,inferInstance⟩
  let c := IsAlgClosure.equiv E S (SeparableClosure E)
  let τ := c.toAlgHom.restrictScalars K
  refine ⟨τ,fun g => ?_⟩
  rw [show finiteProj E g=1 ↔ g ∈ E.toIntermediateField.fixingSubgroup by
    simpa [eq_comm] using equalOnFinite E 1 g]
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨u,rfl⟩ x hx
    apply c.injective
    change τ (absoluteGaloisGroupMap τ u (algebraMap E S ⟨x,hx⟩)) = c (algebraMap E S ⟨x,hx⟩)
    rw [absoluteGaloisGroupMap_commutes]
    change u (c _) = _
    rw [AlgEquiv.commutes,AlgEquiv.commutes]
  · intro fix
    let y : S ≃ₐ[E] S := { g.toRingEquiv with commutes' := fun x => fix x.val x.property }
    refine ⟨(c.symm.trans y).trans c,?_⟩
    apply AlgEquiv.ext
    intro x
    apply τ.injective
    change τ (absoluteGaloisGroupMap τ _ x) = τ (g x)
    rw [absoluteGaloisGroupMap_commutes]
    change c (y (c.symm (c x))) = c (y x)
    rw [AlgEquiv.symm_apply_apply]
end
end PhaseTwenty
#check @PhaseTwenty.splittingRestriction
#print axioms PhaseTwenty.splittingRestriction
