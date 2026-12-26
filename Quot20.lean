import Power20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem pQuotient (A : Type) [AddCommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (AbsoluteGaloisGroup K) A] [ContinuousSMul (AbsoluteGaloisGroup K) A]
    (hp : ∀ g : AbsoluteGaloisGroup K,∃ k : ℕ,∀ x : A, g^(p^k) • x=x) :
    ∃ E : fieldStage K, IsPGroup p (E ≃ₐ[K] E) ∧
      ∃ d : DistribMulAction (E ≃ₐ[K] E) A, letI := d; ∀ g (x : A), finiteProj E g • x=g • x := by
  classical
  let π := DistribMulAction.toAddAut (AbsoluteGaloisGroup K) A
  let Q := π.range
  letI : TopologicalSpace Q := ⊥
  haveI : DiscreteTopology Q := ⟨rfl⟩
  let q : AbsoluteGaloisGroup K →* Q := π.rangeRestrict
  let i (y : Q) (x : A) := y.val.toAdd x
  have inj : Function.Injective i := by
    intro u v h
    apply Subtype.ext
    exact congrArg Multiplicative.ofAdd (AddEquiv.ext (fun x => congrFun h x))
  have c : Continuous q := by
    have c' : Continuous (i ∘ q) := continuous_pi fun x =>
      (continuous_id (X:=AbsoluteGaloisGroup K)).smul (continuous_const (y:=x))
    have h := (continuous_of_discreteTopology (f:=Function.invFun i)).comp c'
    rwa [← Function.comp_assoc, (Function.leftInverse_invFun inj).comp_eq_id,Function.id_comp] at h
  have sur : Function.Surjective q := π.rangeRestrict_surjective
  have pg : IsPGroup p Q := by
    intro u
    obtain ⟨g,rfl⟩ := sur u
    obtain ⟨k,hk⟩ := hp g
    refine ⟨k,inj ?_⟩
    rw [← map_pow]
    exact funext hk
  obtain ⟨E,r,hr⟩ := finiteQuotientField (K:=K) ⟨q,c⟩ sur
  let d : DistribMulAction (E ≃ₐ[K] E) A := {
    smul := fun g => i (r g)
    one_smul := by intro x;change i (r 1) x=x;rw [map_one];rfl
    mul_smul := by intro g h x;change i (r (g*h)) x=_;rw [map_mul];rfl
    smul_add := fun g => map_add (r g).val.toAdd
    smul_zero := fun g => map_zero (r g).val.toAdd }
  exact ⟨E,pg.of_equiv r.symm,d,fun g x => congrArg (fun u => i u x) (hr g)⟩
end
end PhaseTwenty
#check @PhaseTwenty.pQuotient
#print axioms PhaseTwenty.pQuotient
