import RootImage18
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification

namespace MasseyResearch
noncomputable section
abbrev fieldStage (K : Type) [Field K] := FiniteGaloisIntermediateField K (SeparableClosure K)
variable (K : Type) [Field K] [NumberField K]
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [IsGalois K E]
abbrev finiteGaloisProjection : AbsoluteGaloisGroup K →ₜ* (E ≃ₐ[K] E) :=
  ⟨AlgEquiv.restrictNormalHom E,InfiniteGalois.restrictNormalHom_continuous E⟩

end
noncomputable section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F]

variable (K H : Type) [Field K] [Algebra K F] [Group H]
abbrev rootProduct := H × (F ≃ₐ[K] F)
def rootProductAction : DistribMulAction (rootProduct F K H) (rootModule p F) where
  smul g x := Additive.ofMul (restrictRootsOfUnity g.2.toMonoidHom p x.toMul)
  one_smul x := by rfl
  mul_smul g h x := by rfl
  smul_zero g := congrArg Additive.ofMul (map_one _)
  smul_add g x y := congrArg Additive.ofMul (map_mul _ _ _)
attribute [local instance] rootProductAction
variable (M : Type) [AddCommGroup M] [DistribMulAction H M]
local instance domainProductAction : DistribMulAction (rootProduct F K H) M :=
  DistribMulAction.compHom M (MonoidHom.fst _ _)
abbrev productCartier := InternalHom (rootProduct F K H) M (rootModule p F)

end
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
theorem finiteInflatedActionContinuous {G H A : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [AddCommGroup A] [DistribMulAction H A] [TopologicalSpace A] [DiscreteTopology A] (π : G →ₜ* H) :
    letI : DistribMulAction G A := DistribMulAction.compHom A π.toMonoidHom
    ContinuousSMul G A := by
  letI : DistribMulAction G A := DistribMulAction.compHom A π.toMonoidHom
  exact ⟨(continuous_of_discreteTopology (f:=fun z : H × A => z.1 • z.2)).comp
     ((π.continuous.comp continuous_fst).prodMk continuous_snd)⟩
variable (E F : fieldStage K)
def jointProjection : AbsoluteGaloisGroup K →ₜ* rootProduct F K (E ≃ₐ[K] E) :=
  ⟨(finiteGaloisProjection K E.toIntermediateField).toMonoidHom.prod (finiteGaloisProjection K F.toIntermediateField).toMonoidHom,
    (finiteGaloisProjection K E.toIntermediateField).continuous.prodMk (finiteGaloisProjection K F.toIntermediateField).continuous⟩

variable (M : Type) [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (E ≃ₐ[K] E) M]
abbrev arithmeticCartier := productCartier p F K (E ≃ₐ[K] E) M
attribute [local instance] rootProductAction domainProductAction
local instance arithmeticCartierAction : DistribMulAction (AbsoluteGaloisGroup K) (arithmeticCartier (p:=p) E F M) :=
  DistribMulAction.compHom _ (jointProjection E F).toMonoidHom
local instance arithmeticCartierContinuous : ContinuousSMul (AbsoluteGaloisGroup K) (arithmeticCartier (p:=p) E F M) :=
  finiteInflatedActionContinuous (A:=arithmeticCartier (p:=p) E F M) (jointProjection E F)

abbrev stageProj (B : Finset (Places K)) := restrictionS K (SeparableClosure K) (↑B)
end
end MasseyResearch
open MasseyResearch
namespace PhaseEighteen
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (e : placeEmbeddings K)
variable (A D : Type) [AddCommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (AbsoluteGaloisGroup K) A] [ContinuousSMul (AbsoluteGaloisGroup K) A]
    [AddCommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    [DistribMulAction (AbsoluteGaloisGroup K) D] [ContinuousSMul (AbsoluteGaloisGroup K) D]

def stageSeparation (p : ℕ) [Fact p.Prime] :=
  ∃ P : Finset (Places K), ∀ U : Finset (Places K), P ⊆ U →
    ∀ [DistribMulAction (GalS K U) A] [ContinuousSMul (GalS K U) A]
      [DistribMulAction (GalS K U) D] [ContinuousSMul (GalS K U) D],
      (∀ g : AbsoluteGaloisGroup K, ∀ x : A,stageProj U g • x = g • x) →
      (∀ g : AbsoluteGaloisGroup K, ∀ x : D,stageProj U g • x = g • x) →
      ∃ f : shaTwo (selectedLoc e U) A →+ (arithmeticShaOne (A:=D) (↑U) e →+ ZMod p),
        Function.Injective f


end
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (e : placeEmbeddings K)
attribute [local instance] arithmeticCartierAction arithmeticCartierContinuous

def twistedStages := ∀ (E F : fieldStage K), IsPGroup p (E ≃ₐ[K] E) →
  ∀ (ζ : F),IsPrimitiveRoot ζ p → IntermediateField.adjoin K {ζ}=⊤ →
  ∀ (M : Type) [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M] [Module (ZMod p) M] [DistribMulAction (E ≃ₐ[K] E) M],
    letI : DistribMulAction (AbsoluteGaloisGroup K) M := DistribMulAction.compHom M (finiteGaloisProjection K E.toIntermediateField).toMonoidHom
    letI : ContinuousSMul (AbsoluteGaloisGroup K) M := finiteInflatedActionContinuous (A:=M) (finiteGaloisProjection K E.toIntermediateField)
    stageSeparation e M (arithmeticCartier (p:=p) E F M) p


end
end PhaseEighteen
#check @MasseyResearch.finiteGaloisProjection
#print axioms MasseyResearch.finiteGaloisProjection
#check @MasseyResearch.jointProjection
#print axioms MasseyResearch.jointProjection
#check @MasseyResearch.arithmeticCartier
#print axioms MasseyResearch.arithmeticCartier
#check @MasseyResearch.stageProj
#print axioms MasseyResearch.stageProj
#check @PhaseEighteen.stageSeparation
#print axioms PhaseEighteen.stageSeparation
#check @PhaseEighteen.twistedStages
#print axioms PhaseEighteen.twistedStages
