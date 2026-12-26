import Cyclo20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch PhaseSeventeen
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
open AdicLiesOver
theorem towerLocal (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (w : Places L) (v : Places K) [w.asIdeal.LiesOver v.asIdeal]
    (i : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (j : SeparableClosure L →ₐ[L] SeparableClosure (w.adicCompletion L)) :
    ∃ r : AbsoluteGaloisGroup K, ∀ g : AbsoluteGaloisGroup (w.adicCompletion L),
      ∃ h : AbsoluteGaloisGroup (v.adicCompletion K),
        absoluteGaloisGroupMap τ (absoluteGaloisGroupMap j g) =
        r⁻¹ * absoluteGaloisGroupMap i h * r := by
  let t : SeparableClosure (v.adicCompletion K) →ₐ[v.adicCompletion K] SeparableClosure (w.adicCompletion L) := IsSepClosed.lift
  let W := w.adicCompletion L
  haveI : IsScalarTower K (v.adicCompletion K) (SeparableClosure (w.adicCompletion L)) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply K (w.adicCompletion L) (SeparableClosure (w.adicCompletion L)),
      IsScalarTower.algebraMap_apply (v.adicCompletion K) (w.adicCompletion L) (SeparableClosure (w.adicCompletion L)),
      IsScalarTower.algebraMap_apply K (v.adicCompletion K) (w.adicCompletion L)]
  haveI : IsScalarTower K L (SeparableClosure (w.adicCompletion L)) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply K (w.adicCompletion L) (SeparableClosure (w.adicCompletion L)),
      IsScalarTower.algebraMap_apply L (w.adicCompletion L) (SeparableClosure (w.adicCompletion L)),
      IsScalarTower.algebraMap_apply K L (w.adicCompletion L)]
  let a := (t.restrictScalars K).comp i
  let b := (j.restrictScalars K).comp τ
  obtain ⟨r,hr⟩ := embeddingsDiffer a b
  have e (x) : t (i (r x)) = j (τ x) := DFunLike.congr_fun hr x
  refine ⟨r,fun g => ⟨absoluteGaloisGroupMap t g,?_⟩⟩
  apply AlgEquiv.ext
  intro x
  apply r.injective
  change _ = r (r.symm (absoluteGaloisGroupMap i (absoluteGaloisGroupMap t g) (r x)))
  rw [AlgEquiv.apply_symm_apply]
  apply i.injective
  apply t.injective
  change t (i (r (absoluteGaloisGroupMap τ (absoluteGaloisGroupMap j g) x))) =
    t (i (absoluteGaloisGroupMap i (absoluteGaloisGroupMap t g) (r x)))
  rw [e,absoluteGaloisGroupMap_commutes,absoluteGaloisGroupMap_commutes,
    absoluteGaloisGroupMap_commutes,absoluteGaloisGroupMap_commutes,e]
end
end PhaseTwenty
#check @PhaseTwenty.towerLocal
#print axioms PhaseTwenty.towerLocal
