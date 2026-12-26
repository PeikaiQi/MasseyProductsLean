import Closure19
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 290000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

attribute [local instance 2000] Rep.hV2
attribute [local instance] rootProductAction domainProductAction arithmeticCartierAction arithmeticCartierContinuous
attribute [local instance] PhaseThirteen.bundledDiscrete PhaseThirteen.rootsAction
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] (e : placeEmbeddings K.1)
    (U : Finset (Places K.1)) (E F : MasseyResearch.fieldStage K.1)
    (M : Type) [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [Module (ZMod p) M] [DistribMulAction (E ≃ₐ[K.1] E) M]
local notation "Ω" => AlgebraicClosure ℚ
local notation "C" => closureIso K

local notation "L" => GroundTheory.ProfCoh.maxUnramifiedOutside K.1 Ω (↑U)
local notation "G" => galUnramifiedOutside K.1 Ω (↑U)
local notation "D" => gsRoots (K:=K) (↑U) p
local notation "Γ" => GalS K.1 (↑U)
abbrev typedIso : Γ ≃ₜ* G := groupIso K (↑U)
local notation "gc" => typedIso (K:=K) U
local notation "P" => rootProduct F K.1 (E ≃ₐ[K.1] E)
local notation "Y" => arithmeticCartier (p:=p) E F M
local notation "q" => stageProj U
local notation "π" => jointProjection E F
local notation "pr" => finiteGaloisProjection K.1 E.toIntermediateField

section
variable [DistribMulAction (GalS K.1 (↑U)) M] [ContinuousSMul (GalS K.1 (↑U)) M]
    [DistribMulAction (GalS K.1 (↑U)) (arithmeticCartier (p:=p) E F M)] [ContinuousSMul (GalS K.1 (↑U)) (arithmeticCartier (p:=p) E F M)] {ζ : F} (hz : IsPrimitiveRoot ζ p)
    (sz : Nat.card (rootsOfUnity p (GroundTheory.ProfCoh.maxUnramifiedOutside K.1 (AlgebraicClosure ℚ) (↑U))) = p)
    (am : ∀ σ : AbsoluteGaloisGroup K.1,∀ x : M, (stageProj U) σ • x = (finiteGaloisProjection K.1 E.toIntermediateField) σ • x)
    (ay : ∀ σ : AbsoluteGaloisGroup K.1,∀ y : (arithmeticCartier (p:=p) E F M), (stageProj U) σ • y = (jointProjection E F) σ • y)
local notation "r" => matchRoots (K:=K.1) (X:=SeparableClosure K.1) («Y»:=Ω) (p:=p) (↑U) C F hz sz
theorem inverseLaw {S H J Q W : Type} [Group S] [Group H] [Group J] [Group Q]
    [TopologicalSpace H] [TopologicalSpace J] [MulAction H W] [MulAction Q W]
    (f : S →* Q) (t : S →* H) (a : H ≃ₜ* J)
    (h : ∀ s (x : W),t s • x=f s • x) (s : S) (x : W) :
    (f s)⁻¹ • x = a.symm ((a (t s))⁻¹) • x := by
  rw [← map_inv f,← map_inv a,ContinuousMulEquiv.symm_apply_apply,← map_inv t,h]

theorem liftEquality {A B Z : Type} (f : A → B) (sf : Function.Surjective f) (u v : B → Z)
    (b : B) (h : ∀ a,u (f a) = v (f a)) : u b = v b := by
  obtain ⟨a,rfl⟩ := sf b
  exact h a
include am ay in
theorem compatibleDual (g : Γ) (y : Y) :
    letI : DistribMulAction G M := restrictAction M (gc).symm.toContinuousMonoidHom
    changeHom (N:=rootModule p F) («L»:=rootModule p L) P G M r (g • y) = (gc) g • changeHom (N:=rootModule p F) («L»:=rootModule p L) P G M r y := by
  letI : DistribMulAction G M := restrictAction M (gc).symm.toContinuousMonoidHom
  let d := changeHom (N:=rootModule p F) («L»:=rootModule p L) P G M r
  refine liftEquality (stageProj U) (restrictionQuotient K.1 U).surjective
    (fun h => d (h • y)) (fun h => (gc) h • d y) g ?_
  intro σ
  refine (congrArg d (ay σ y)).trans ?_
  refine changeHomLaw («P»:=P) («G»:=G) (M:=M) r ((π) σ) ((gc) ((q) σ)) ?_ ?_ y
  · intro x
    exact inverseLaw (W:=M) (pr).toMonoidHom (q).toMonoidHom (gc) am σ x
  · intro x
    exact matchAction (K:=K.1) (p:=p) (X:=SeparableClosure K.1) («Y»:=Ω) (↑U) C F hz sz σ x

include am ay hz in
theorem dualKernel (size : Nat.card (rootsOfUnity p L)=p) :
    let _ : DistribMulAction G M := restrictAction M (gc).symm.toContinuousMonoidHom
    let _ : ContinuousSMul G M := changedContinuous (M:=M) (gc).symm
    let _ : Finite (bundled G M) := inferInstanceAs (Finite M)
    letI : IsDiscreteRep (dualRep D (bundled G M)) := isDiscreteRep_dualRep D (bundled G M)
    Nonempty (arithmeticShaOne (A:=Y) (↑U) e ≃+ selectedTwist e U (dualRep D (bundled G M))) := by
  let _ : DistribMulAction G M := restrictAction M (gc).symm.toContinuousMonoidHom
  let _ : ContinuousSMul G M := changedContinuous (M:=M) (gc).symm
  let _ : Finite (bundled G M) := inferInstanceAs (Finite M)
  letI : IsDiscreteRep (dualRep D (bundled G M)) := isDiscreteRep_dualRep D (bundled G M)
  let u := changeHom (N:=rootModule p F) («L»:=rootModule p L) P G M (matchRoots (K:=K.1) (X:=SeparableClosure K.1) («Y»:=Ω) (p:=p) (↑U) C F hz size)
  let b := linearDualEquiv G M (rootModule p L)
  refine ⟨changeKernel (gc) (selectedLoc e (↑U)) (dualRep D (bundled G M)) (u.trans b) ?_⟩
  intro g x
  exact (congrArg b (compatibleDual (K:=K) U E F M hz size am ay g x)).trans
    (dualAction ((gc) g) (u x))

include am ay hz in
theorem stagePerfect (odd : Odd p) (cover : ∀ v : Places K.1, (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ U) :
    Nonempty (shaTwo (selectedLoc e (↑U)) M ≃+ (arithmeticShaOne (A:=Y) (↑U) e →+ ZMod p)) := by
  have size : Nat.card (rootsOfUnity p L)=p :=
    (Nat.card_congr (Classical.choice (nonempty_addEquiv_gsRoots_of_mem (K:=K) (↑U) cover)).toEquiv).trans (Nat.card_zmod p)
  have i := dualKernel (p:=p) e U E F M hz am ay size
  have j := selectedTwistedPairing (p:=p) e U odd cover M (killPrime (p:=p))
  let _ : DistribMulAction G M := restrictAction M (gc).symm.toContinuousMonoidHom
  let _ : ContinuousSMul G M := changedContinuous (M:=M) (gc).symm
  let _ : Finite (bundled G M) := inferInstanceAs (Finite M)
  letI : IsDiscreteRep (dualRep D (bundled G M)) := isDiscreteRep_dualRep D (bundled G M)
  let l := Classical.choice i
  let a := Classical.choice j
  refine ⟨a.trans ?_⟩
  exact {
    toFun := fun f => f.comp l.toAddMonoidHom
    invFun := fun f => f.comp l.symm.toAddMonoidHom
    left_inv := fun f => AddMonoidHom.ext fun x => congrArg f (l.apply_symm_apply x)
    right_inv := fun f => AddMonoidHom.ext fun x => congrArg f (l.symm_apply_apply x)
    map_add' := fun _ _ => rfl }
end

theorem twistedStagesAt (odd : Odd p) : twistedStages (p:=p) e := by
  classical
  intro E F _ ζ prim _ M _ _ _ _ _ _
  refine ⟨primesOverP K.1 p,?_⟩
  intro U hu _ _ _ _ h k
  let i := Classical.choice (stagePerfect e U E F M prim h k odd
    (fun v hv => hu ((mem_primesOverP K.1 p v).mpr hv)))
  exact ⟨i.toAddMonoidHom,i.injective⟩

end
end PhaseNineteen


#check @PhaseNineteen.typedIso
#print axioms PhaseNineteen.typedIso
#check @PhaseNineteen.liftEquality
#print axioms PhaseNineteen.liftEquality
#check @PhaseNineteen.compatibleDual
#print axioms PhaseNineteen.compatibleDual
#check @PhaseNineteen.dualKernel
#print axioms PhaseNineteen.dualKernel
#check @PhaseNineteen.stagePerfect
#print axioms PhaseNineteen.stagePerfect
#check @PhaseNineteen.twistedStagesAt
#print axioms PhaseNineteen.twistedStagesAt
#check @PhaseNineteen.inverseLaw
#print axioms PhaseNineteen.inverseLaw
