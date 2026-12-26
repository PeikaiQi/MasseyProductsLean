import Quot20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open PhaseEighteen
variable (A D : Type) [AddCommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (AbsoluteGaloisGroup K) A] [ContinuousSMul (AbsoluteGaloisGroup K) A]
    [AddCommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    [DistribMulAction (AbsoluteGaloisGroup K) D] [ContinuousSMul (AbsoluteGaloisGroup K) D]

variable (e : placeEmbeddings K)
def eventualZero (V : Type) [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [DistribMulAction (AbsoluteGaloisGroup K) V] :=
  ∃ C : Finset (Places K), ∀ U : Finset (Places K), C⊆U →
    ∀ [DistribMulAction (GalS K U) V] [ContinuousSMul (GalS K U) V],
      (∀ g : AbsoluteGaloisGroup K, ∀ x : V,stageProj U g • x = g • x) →
      ∀ x : shaTwo (selectedLoc e (↑U)) V,x.val=0
theorem eventualCore (fin : ∀ (B : Finset (Places K)) [DistribMulAction (GalS K B) D] [ContinuousSMul (GalS K B) D],
    (∀ v : Places K, (Nat.card D : 𝓞 K) ∈ v.asIdeal → v ∈ B) → Finite (H1 (GalS K B) D)) (pt : stageSeparation e A D p)
    (hz : ∀ y : shaOne (absoluteLoc K e) D, y.val=0) :
    eventualZero e A := by
  classical
  obtain ⟨P,hP⟩ := pt
  have ne : (Nat.card D : 𝓞 K) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let W := (Ideal.finite_factors (I:=Ideal.span {(Nat.card D : 𝓞 K)}) (by
    rw [ne_eq,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot];exact ne)).toFinset
  obtain ⟨B,inc,d⟩ := actionStage D (P ∪ W)
  have pb : P ⊆ B := Finset.subset_union_left.trans inc
  obtain ⟨ab,cb,hb⟩ := d B (Finset.Subset.refl _)
  haveI : Finite (H1 (GalS K (↑B)) D) := fin B (by
    intro v hv; apply inc;apply Finset.mem_union_right
    simpa only [W,Set.Finite.mem_toFinset,Set.mem_setOf_eq,Ideal.dvd_span_singleton] using hv)
  obtain ⟨C,bc,stable⟩ := stableArithmeticOne e B D hb
  refine ⟨C,?_⟩
  intro U cu au ca ha x
  have bu := bc.trans cu
  obtain ⟨du,cd,hd⟩ := d U bu
  have h : (B:Set _) ⊆ (↑U : Set (Places K)) := bu
  have agree (g : GalS K U) (y : D) : transition K h g • y = g • y := by
    obtain ⟨g,rfl⟩ := (restrictionQuotient K (↑U)).surjective g
    change transition K h (stageProj U g) • y = stageProj U g • y
    rw [stageSquare bu,hb,hd]
  obtain ⟨iso⟩ := stable (↑U) cu h agree
  obtain ⟨j,inj⟩ := hP U (pb.trans bu) ha hd
  have zero : x = 0 := by
    apply inj
    rw [map_zero]
    ext y
    have zy : y = 0 := iso.injective ((show iso y = 0 from Subtype.ext (hz _)).trans iso.map_zero.symm)
    rw [zy,map_zero];rfl
  exact congrArg Subtype.val zero
end
noncomputable section
open GroundTheory.Global
attribute [local instance] arithmeticCartierAction arithmeticCartierContinuous
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] (e : placeEmbeddings K.1)
theorem eventualP (no : ¬hasRoots K.1 p)
    (E : fieldStage K.1) (pg : IsPGroup p (E ≃ₐ[K.1] E)) (M : Type) [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [Module (ZMod p) M] [DistribMulAction (E ≃ₐ[K.1] E) M] (act : DistribMulAction (AbsoluteGaloisGroup K.1) M) [ContinuousSMul (AbsoluteGaloisGroup K.1) M]
    (eq : act=DistribMulAction.compHom M (finiteGaloisProjection K.1 E.toIntermediateField).toMonoidHom) :
    eventualZero e M := by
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
  exact eventualCore (p:=p) M (arithmeticCartier (p:=p) E F M) e (fun B _ _ => finiteStageOne (K:=K) B _) (pt E F pg z hz hg M)
    (cyclotomicShaOneZero E F hz hg M e no pg)



theorem eventualBlock (no : ¬hasRoots K.1 p) {n : ℕ} {χ : Fin n → AbsoluteGaloisGroup K.1 → ZMod p}
    (D : DefiningSystem (AbsoluteGaloisGroup K.1) (ZMod p) n χ) (S : PrefixInterval n) :
    eventualZero e (BlockSpace D S) := by
  obtain ⟨E,pg,d,h⟩ := pQuotient (K:=K.1) (p:=p) (BlockSpace D S)
    (fun g => ⟨n+1,fun x => funext fun i => blockPower D S g (n+1) x i (by omega)⟩)
  exact eventualP (K:=K) e no E pg _ inferInstance (distribActionExt _ _ (fun g a => (h g a).symm))
end
end PhaseTwenty
#check @PhaseTwenty.eventualZero
#print axioms PhaseTwenty.eventualZero
#check @PhaseTwenty.eventualCore
#print axioms PhaseTwenty.eventualCore
#check @PhaseTwenty.eventualP
#print axioms PhaseTwenty.eventualP
#check @PhaseTwenty.eventualBlock
#print axioms PhaseTwenty.eventualBlock
