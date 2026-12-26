import DualSide18
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
open TauCeti.RestrictedRamification PhaseSixteen PhaseSeventeen

attribute [local instance 2000] Rep.hV2
local notation "Ω" => AlgebraicClosure ℚ
variable {K : FiniteSubfield} (S : Set (HeightOneSpectrum (𝓞 K.1))) [Fintype S]
  (e : ∀ v : S, Ω →ₐ[K.1] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 K.1)).adicCompletion K.1))
  {p : ℕ} [Fact p.Prime] (cover : ∀ v : HeightOneSpectrum (𝓞 K.1), (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ S)
  (odd : Odd p)
local notation "φ" => gsFinFamily S e
local notation "D" => gsRoots S p
local notation "G" => galUnramifiedOutside K.1 Ω S
local notation "Z" => zmodRep.{0} G p
local notation "M" => dualRep D Z
local notation "B" => dualRep D M
local notation "I₀" => gsLocalInvRootsQZ S e p
local instance : IsDiscreteRep M := isDiscreteRep_dualRep D Z
local instance (v : S) : IsDiscreteRep (Rep.res ((φ) v).toMonoidHom M) :=
  isDiscreteRep_res_dualRep_of_finite D Z ((φ) v)
include cover odd in
theorem mixedRootImage :
    let _ : Finite D := finite_of_nonempty_addEquiv (nonempty_addEquiv_gsRoots_of_mem S cover)
    let _ : Finite M := finite_dualRep
    let _ : IsDiscreteRep B := isDiscreteRep_dualRep D M
    let _ (v : S) : IsDiscreteRep (Rep.res ((φ) v).toMonoidHom B) :=
      isDiscreteRep_res_dualRep_of_finite D M ((φ) v)
    ∃ (b : B ≃+ ZMod p) (hb : ∀ g (x : B),(B).ρ g x=x),
      (∀ v : S, Function.Bijective (ptLocalPairing φ D M I₀ v (show 1+1=2 from rfl))) ∧
      ∀ x : ∀ v, cohomology (Rep.res ((φ) v).toMonoidHom M) 1,
        (∀ y : scalarChars p G, ∑ v, ptLocalPairing φ D M I₀ v (show 1+1=2 from rfl) (x v)
          ((charComparison (Rep.res ((φ) v).toMonoidHom B) b (fun g => hb ((φ) v g))).choose.symm
            (pullChar ((φ) v) y)) = 0) →
        ∃ z : cohomology M 1, (ptGlobalToLocal φ M 1).hom z = x := by
  have hd : Nonempty (D ≃+ ZMod p) := nonempty_addEquiv_gsRoots_of_mem S cover
  let _ : Finite D := finite_of_nonempty_addEquiv hd
  let _ : Finite M := finite_dualRep
  let _ : IsDiscreteRep B := isDiscreteRep_dualRep D M
  let _ (v : S) : IsDiscreteRep (Rep.res ((φ) v).toMonoidHom B) :=
    isDiscreteRep_res_dualRep_of_finite D M ((φ) v)
  have hm : ∀ x : M,p • x=0 := nsmul_dualRep_eq_zero_of_nsmul (nsmul_zmodRep_eq_zero _ p)
  have bij := bijective_toDualDual hd (nsmul_zmodRep_eq_zero G p)
  let b : B ≃+ ZMod p := (AddEquiv.ofBijective (toDualDual D Z).hom.toAddMonoidHom bij).symm.trans AddEquiv.ulift
  have hb (g : G) (x : B) : (B).ρ g x=x := by
    obtain ⟨z,rfl⟩ := bij.2 x
    exact (Rep.hom_comm_apply (toDualDual D Z) g z).symm
  refine ⟨b,hb,finitePerfect S e cover M hm,?_⟩
  intro x ann
  apply (finiteImage S e cover (Or.inl odd) M hm x).mp
  intro y
  refine Eq.trans ?_ (ann ((charComparison B b hb).choose y))
  apply Finset.sum_congr rfl
  intro v _
  exact congrArg (ptLocalPairing φ D M I₀ v (show 1+1=2 from rfl) (x v))
    ((AddEquiv.symm_apply_eq _).mpr (characterSquare B b hb ((φ) v) y).symm).symm

end
end PhaseEighteen

#check @PhaseEighteen.mixedRootImage
#print axioms PhaseEighteen.mixedRootImage
