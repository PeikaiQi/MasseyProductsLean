import Twist19
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 260000
attribute [local instance] rootTopology rootDiscrete cycloAutAction stageRootAction stageRootContinuous pulledStageAction pulledStageContinuous
variable {K Y : Type} [Field K] [NumberField K] [Field Y] [Algebra K Y] [IsGalois K Y]
  {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
  (B T : Finset (Places K)) (F : FiniteGaloisIntermediateField K (unramifiedStage B))
  {ζ : F} (hz : IsPrimitiveRoot ζ p) (c : SeparableClosure K ≃ₐ[K] Y)
local notation "U" => (B∪T : Finset (Places K))
local notation "gc" => autChange (stageIso (↑U : Set (Places K)) c)
local notation "L" => GroundTheory.ProfCoh.maxUnramifiedOutside K Y (↑U)
local notation "j" => (GroundTheory.ProfCoh.maxUnramifiedOutside K Y (↑U)).val
local notation "Γ" => GalS K (↑U)
local notation "i" => ((unramifiedStage B).val.comp F.toIntermediateField.val)
local notation "f" => (c.toAlgHom.comp i).toRingHom
include hz in
theorem compareRoots (sz : Nat.card (rootsOfUnity p L)=p) :
    ∃ r : rootModule p F ≃+ rootModule p L, ∀ (g : Γ) x, r (g • x) =
      Additive.ofMul (restrictRootsOfUnity ((gc) g) p (r x).toMul) := by
  have k := (hz.map_of_injective (f).injective).card_rootsOfUnity
  let a := rootEq (p:=p) (F:=↥F) (Y:=Y) f hz.card_rootsOfUnity k
  let b := rootEq (p:=p) (F:=↥L) (Y:=Y) (j).toRingHom sz k
  let r := a.trans b.symm
  have val (x : rootModule p F) : (j) (r x).toMul.val.val = c ((i) x.toMul.val.val) :=
    congrArg (fun t : rootModule p Y => t.toMul.val.val) (b.apply_symm_apply (a x))
  refine ⟨r,fun g x => ?_⟩
  refine liftEquality (stageProj U) (restrictionQuotient K U).surjective
    (fun h => r (h • x)) (fun h => Additive.ofMul (restrictRootsOfUnity ((gc) h) p (r x).toMul)) g ?_
  intro σ
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  apply (j).injective
  refine (val _).trans ?_
  refine Eq.trans ?_ (changeGlobal (K:=K) (↑U) c σ (r x).toMul.val.val).symm
  rw [val,AlgEquiv.symm_apply_apply]
  apply congrArg c
  have ht : enlargeMap B T (stageProj U σ) = stageProj B σ := transitionSpec _ _ _
  change (i) ((enlargeMap B T (stageProj U σ)).restrictNormal F.toIntermediateField x.toMul.val.val) = _
  rw [ht]
  exact (congrArg (unramifiedStage B).val
    ((stageProj B σ).restrictNormal_commutes F.toIntermediateField x.toMul.val.val)).trans
      (σ.restrictNormal_commutes (unramifiedStage B) (F.toIntermediateField.val x.toMul.val.val))
end
end PhaseNineteen

#check @PhaseNineteen.compareRoots
#print axioms PhaseNineteen.compareRoots
