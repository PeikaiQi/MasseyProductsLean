import Local19
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 290000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

attribute [local instance 2000] Rep.hV2
theorem swapValue {H J W : Type} [AddCommGroup H] [AddCommGroup J] [AddCommGroup W]
    (r : H ≃+ J) (u : W ≃+ J) (a : H → H) (b : J → J) (c : W → W)
    (hw : ∀ x, u (c x) = b (u x)) (hr : ∀ x, r (a x) = b (r x)) (x : H) :
    (r.trans u.symm) (a x) = c ((r.trans u.symm) x) := by
  apply u.injective
  change u (u.symm (r (a x))) = u (c (u.symm (r x)))
  rw [u.apply_symm_apply,hr,hw,u.apply_symm_apply]
attribute [local instance] rootTopology rootDiscrete cycloAutAction stageRootAction stageRootContinuous pulledStageAction pulledStageContinuous
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)]
  (B T : Finset (Places K.1)) (F : FiniteGaloisIntermediateField K.1 (unramifiedStage B))
  {ζ : F} (hz : IsPrimitiveRoot ζ p)
local notation "X" => SeparableClosure K.1
local notation "Ω" => AlgebraicClosure ℚ
local notation "C" => closureIso K
local notation "U" => (B∪T : Finset (Places K.1))
local notation "gc" => typedIso (K:=K) U
local notation "L" => GroundTheory.ProfCoh.maxUnramifiedOutside K.1 Ω (↑U)
local notation "j" => (GroundTheory.ProfCoh.maxUnramifiedOutside K.1 Ω (↑U)).val
local notation "G" => galUnramifiedOutside K.1 Ω (↑U)
local notation "D" => gsRoots (K:=K) (↑U) p
local notation "Γ" => GalS K.1 (↑U)
local notation "M" => dualRep D (zmodRep.{0} G p)
local notation "i" => ((unramifiedStage B).val.comp F.toIntermediateField.val)
local notation "f" => ((C).toAlgHom.comp i).toRingHom
include hz in
theorem rootCoefficient (sz : Nat.card (rootsOfUnity p L)=p) :
    ∃ u : rootModule p F ≃+ M, ∀ (g : Γ) x, u (g • x) = (M).ρ ((gc) g) (u x) := by
  have ar := compareRoots (K:=K.1) (Y:=Ω) (p:=p) B T F hz (closureIso K) sz
  let r := ar.choose
  let d := zmodDualHom p D
  let u := AddEquiv.ofBijective d.hom.toAddMonoidHom (bijective_zmodDualHom p D (nsmul_gsRoots (K:=K) (↑U) p))
  refine ⟨r.trans u.symm,fun g x => ?_⟩
  exact swapValue r u (fun y => g • y) (fun z => (D).ρ ((gc) g) z) (fun t => (M).ρ ((gc) g) t)
    (fun t => Rep.hom_comm_apply d ((gc) g) t) (ar.choose_spec g) x
end
end PhaseNineteen

#check @PhaseNineteen.swapValue
#print axioms PhaseNineteen.swapValue
#check @PhaseNineteen.rootCoefficient
#print axioms PhaseNineteen.rootCoefficient
