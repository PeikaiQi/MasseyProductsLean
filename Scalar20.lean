import Tower20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch PhaseSeventeen
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem scalarHasse (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (a : scalarChars p (AbsoluteGaloisGroup K))
    (zero : ∀ v g, a.val (absoluteGaloisGroupMap (τ v) g)=0)
    (x : AbsoluteGaloisGroup K) : a.val x=0 := by
  classical
  obtain ⟨B,_,f,cf,h⟩ := descendPrimitive ∅ a.val a.property.1
  have sur : Function.Surjective (stageProj B) := (restrictionQuotient K _).surjective
  let b : globalChars p K B := ⟨f,cf,by
    intro g k
    obtain ⟨g,rfl⟩ := sur g
    obtain ⟨k,rfl⟩ := sur k
    rw [← map_mul,h,h,h,a.property.2]⟩
  obtain ⟨v,_,he,_⟩ := (simultaneousFrob τ B b b (stageProj B x)).nonempty
  rw [← h]
  refine he.symm.trans ?_
  change f (stageProj B (absoluteGaloisGroupMap (τ v) (frob (v.adicCompletion K)))) = 0
  rw [h,zero]
end
end PhaseTwenty
#check @PhaseTwenty.scalarHasse
#print axioms PhaseTwenty.scalarHasse
