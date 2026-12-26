import Sha20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField

theorem finiteQuotientField {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (q : AbsoluteGaloisGroup K →ₜ* Q) (onto : Function.Surjective q) :
    ∃ (F : FiniteGaloisIntermediateField K (SeparableClosure K)) (r : (F ≃ₐ[K] F) ≃* Q),
      ∀ g,r (AlgEquiv.restrictNormalHom F g)=q g := by
  let H : ClosedSubgroup (AbsoluteGaloisGroup K) := ⟨q.ker,isClosed_singleton.preimage q.continuous⟩
  haveI : H.Normal := q.toMonoidHom.normal_ker
  let L := IntermediateField.fixedField H.toSubgroup
  have hfix : L.fixingSubgroup=q.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).mp
    (by rw [show L.fixingSubgroup.carrier=(q.ker : Set _) from congrArg SetLike.coe hfix];exact (isOpen_discrete ({1} : Set Q)).preimage q.continuous)
  have gal : IsGalois K L := (InfiniteGalois.normal_iff_isGalois L).mp (by rw [hfix];infer_instance)
  let u := InfiniteGalois.normalAutEquivQuotient H
  let v := QuotientGroup.quotientKerEquivOfSurjective q.toMonoidHom onto
  refine ⟨⟨L⟩,u.symm.trans v,?_⟩
  intro g
  change v (u.symm (u (QuotientGroup.mk g)))=q g
  rw [MulEquiv.symm_apply_apply];rfl

theorem distribActionExt {H A : Type} [Monoid H] [AddMonoid A] (a b : DistribMulAction H A)
    (same : ∀ g x,a.smul g x=b.smul g x) : a=b := by
  rcases a with @⟨@⟨@⟨⟨fa⟩,_⟩,_⟩,_,_⟩
  rcases b with @⟨@⟨@⟨⟨fb⟩,_⟩,_⟩,_,_⟩
  have eq : fa=fb := funext (fun g => funext (same g))
  subst fb;rfl

theorem verifiedFinitePlaceScalarDuality : finitePlaceScalarDuality (K:=K) (p:=p) :=
  PhaseSixteen.finiteScalar
end
noncomputable section
open GroundTheory.Global
attribute [local instance] arithmeticCartierAction arithmeticCartierContinuous
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] (e : placeEmbeddings K.1)
theorem cofinalZero (no : ¬hasRoots K.1 p)
    (E : fieldStage K.1) (pg : IsPGroup p (E ≃ₐ[K.1] E)) (M : Type) [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [Module (ZMod p) M] [DistribMulAction (E ≃ₐ[K.1] E) M] (act : DistribMulAction (AbsoluteGaloisGroup K.1) M) [ContinuousSMul (AbsoluteGaloisGroup K.1) M]
    (eq : act=DistribMulAction.compHom M (finiteGaloisProjection K.1 E.toIntermediateField).toMonoidHom) :
    ∀ x : shaTwo (absoluteLoc K.1 e) M,x.val=0 := by
  subst act
  letI : DistribMulAction (AbsoluteGaloisGroup K.1) M := DistribMulAction.compHom M (finiteGaloisProjection K.1 E.toIntermediateField).toMonoidHom
  letI : ContinuousSMul (AbsoluteGaloisGroup K.1) M := finiteInflatedActionContinuous (A:=M) (finiteGaloisProjection K.1 E.toIntermediateField)
  let ex := chooseCyclotomicField (K:=K.1) (p:=p)
  let F := ex.choose
  let z := ex.choose_spec.choose
  have hz := ex.choose_spec.choose_spec.1
  have hg := ex.choose_spec.choose_spec.2
  have odd : Odd p := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h|h
    · subst p
      exact False.elim (no ⟨-1,IsPrimitiveRoot.neg_one 0 (by decide)⟩)
    · exact Nat.odd_iff.mpr h
  have pt := PhaseNineteen.twistedStagesAt (K:=K) e odd
  exact cofinalSeparation (K:=K) (p:=p) e M (arithmeticCartier (p:=p) E F M) (pt E F pg z hz hg M)
    (cyclotomicShaOneZero E F hz hg M e no pg)


end
end PhaseTwenty
#check @PhaseTwenty.finiteQuotientField
#print axioms PhaseTwenty.finiteQuotientField
#check @PhaseTwenty.distribActionExt
#print axioms PhaseTwenty.distribActionExt
#check @PhaseTwenty.verifiedFinitePlaceScalarDuality
#print axioms PhaseTwenty.verifiedFinitePlaceScalarDuality
#check @PhaseTwenty.cofinalZero
#print axioms PhaseTwenty.cofinalZero
