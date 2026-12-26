import Finite19
import Split19
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

variable {P G M W N L : Type} [Group P] [Group G] [AddCommGroup M] [AddCommGroup W]
  [AddCommGroup N] [AddCommGroup L]
  [DistribMulAction P M] [DistribMulAction P W] [DistribMulAction P N]
  [DistribMulAction G M] [DistribMulAction G W] [DistribMulAction G L]

theorem coefficientSquare (r : N ≃+ L) (f : M →+[P] W) (g : M →+[G] W)
    (h : ∀ m,f m=g m) (y : InternalHom P W N) :
    changeHom P G M r (InternalHom.precomp P f y) =
      InternalHom.precomp G g (changeHom P G W r y) := by
  apply InternalHom.ext
  apply AddMonoidHom.ext
  intro x
  exact congrArg (fun t => r (y.toAddMonoidHom t)) (h x)

theorem linearSquare (r : N ≃+ L) (f : M →+[P] W) (g : M →+[G] W)
    (h : ∀ m,f m=g m) (y : InternalHom P W N) :
    linearDualEquiv G M L (changeHom P G M r (InternalHom.precomp P f y)) =
      (dualMap (bundled G L) (bundledMap g)).hom (linearDualEquiv G W L (changeHom P G W r y)) :=
  (congrArg (linearDualEquiv G M L) (coefficientSquare r f g h y)).trans (dualArrow g _)

end
end PhaseNineteen
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

set_option maxHeartbeats 3200000
attribute [local instance 2000] Rep.hV2
attribute [local instance] rootTopology rootDiscrete cycloAutAction stageRootAction stageRootContinuous pulledStageAction pulledStageContinuous
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)]
  (e : placeEmbeddings K.1)
theorem rootPoitouTateAt (odd : Odd p) : rootPoitouTate (p:=p) e := by
  intro B cov F ζ hz T dis
  let U := B ∪ T
  have cover : ∀ v : Places K.1, (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ U :=
    fun v hv => Finset.mem_union_left _ (cov ((mem_primesOverP K.1 p v).mpr hv))
  have sz : Nat.card (rootsOfUnity p (GroundTheory.ProfCoh.maxUnramifiedOutside K.1 (AlgebraicClosure ℚ) (↑U)))=p :=
    (Nat.card_congr (Classical.choice (nonempty_addEquiv_gsRoots_of_mem (K:=K) (↑U) cover)).toEquiv).trans (Nat.card_zmod p)
  have ar := rootCoefficient (K:=K) B T F hz sz
  let u := ar.choose
  have hu := ar.choose_spec
  refine splitLift e (rootModule p F) B T dis odd (ordinaryArch (K:=K) (Or.inl odd)) ?_ ?_
  · intro x
    exact u.injective ((map_nsmul u p x).trans
      ((nsmul_dualRep_eq_zero_of_nsmul (D:=gsRoots (K:=K) (↑U) p) (nsmul_zmodRep_eq_zero (galUnramifiedOutside K.1 (AlgebraicClosure ℚ) (↑U)) p) (u x)).trans (map_zero u).symm))
  · exact realizeFinite (K:=K) e U cover odd (rootModule p F) u hu
end
end PhaseNineteen
#check @PhaseNineteen.coefficientSquare
#print axioms PhaseNineteen.coefficientSquare
#check @PhaseNineteen.linearSquare
#print axioms PhaseNineteen.linearSquare
#check @PhaseNineteen.rootPoitouTateAt
#print axioms PhaseNineteen.rootPoitouTateAt
