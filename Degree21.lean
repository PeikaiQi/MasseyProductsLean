import Results21
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch PhaseSeventeen
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace MasseyProducts
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
open AdicLiesOver
open GroundTheory.LocalField.Abstract ValuativeRel
theorem towerDegree (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (w : Places L) (v : Places K) [w.asIdeal.LiesOver v.asIdeal]
    (one : w.asIdeal.inertiaDeg (𝓞 K)=1)
    (i : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (j : SeparableClosure L →ₐ[L] SeparableClosure (w.adicCompletion L)) :
    ∃ r : AbsoluteGaloisGroup K, ∀ g : AbsoluteGaloisGroup (w.adicCompletion L),
      ∃ h : AbsoluteGaloisGroup (v.adicCompletion K),
        (degreeMap (w.adicCompletion L) g = Multiplicative.ofAdd 1 →
          degreeMap (v.adicCompletion K) h = Multiplicative.ofAdd 1) ∧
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
  refine ⟨r,fun g => ⟨absoluteGaloisGroupMap t g,?_,?_⟩⟩
  · intro dg
    have size : Nat.card 𝓀[v.adicCompletion K] = Nat.card 𝓀[w.adicCompletion L] := by
      rw [natCard_residueField_adicCompletion,natCard_residueField_adicCompletion]
      simpa [one] using Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
    apply (unramifiedDegree_eq_ofAdd_one_iff _).mpr
    intro x hx
    have mem : t x∈GroundTheory.LocalField.unramifiedRoots (w.adicCompletion L) (SeparableClosure (w.adicCompletion L)) := by
      obtain ⟨n,hn,eq⟩ := hx
      exact ⟨n,hn,by rw [← size,← map_pow,eq,map_one]⟩
    apply t.injective
    change t (absoluteGaloisGroupMap t g x)=t (x^_)
    rw [absoluteGaloisGroupMap_commutes,map_pow,size]
    exact (unramifiedDegree_eq_ofAdd_one_iff g).mp dg _ mem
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
end MasseyProducts
#check @MasseyProducts.towerDegree
#print axioms MasseyProducts.towerDegree
