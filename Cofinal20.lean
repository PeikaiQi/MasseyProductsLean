import Stable20
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 225000
set_option quotPrecheck false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification MasseyResearch
open PhaseThirteen PhaseFourteen PhaseFifteen PhaseNineteen PhaseEighteen
open NumberField GroundTheory.Global GroundTheory.ProfCoh
namespace PhaseTwenty
noncomputable section
attribute [local instance 2000] Rep.hV2
attribute [local instance] PhaseThirteen.bundledDiscrete
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] (e : placeEmbeddings K.1)
section
variable (V : Finset (Places K.1))
local notation "G" => galUnramifiedOutside K.1 (AlgebraicClosure ℚ) (↑V)
local notation "Γ" => GalS K.1 (↑V)
local notation "a" => (typedIso (K:=K) V).symm
theorem finiteStageOne (D : Type) [AddCommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    [DistribMulAction Γ D] [ContinuousSMul Γ D]
    (cover : ∀ v : Places K.1, (Nat.card D : 𝓞 K.1) ∈ v.asIdeal → v ∈ V) :
    Finite (H1 Γ D) := by
  letI : DistribMulAction G D := restrictAction D (a).toContinuousMonoidHom
  letI : ContinuousSMul G D := changedContinuous (M:=D) a
  letI : Finite (bundled G D) := inferInstanceAs (Finite D)
  letI : Finite (cohomology (bundled G D) 1) := finite_cohomology_gs K (↑V) (bundled G D) cover 1 (by decide)
  have h (g : G) (x : D) : g • x=(bundled G D).ρ g x := rfl
  let i : cohomology (bundled G D) 1 ≃+ H1 G D := (compareOne (bundled G D) h).choose
  letI : Finite (H1 G D) := Finite.of_surjective i i.surjective
  let j : H1 Γ D ≃+ H1 G D := coOne a (AddEquiv.refl D) (fun _ _ => rfl)
  exact Finite.of_injective j j.injective
end
end
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (e : placeEmbeddings K)
variable (A D : Type) [AddCommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (AbsoluteGaloisGroup K) A] [ContinuousSMul (AbsoluteGaloisGroup K) A]
    [AddCommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    [DistribMulAction (AbsoluteGaloisGroup K) D] [ContinuousSMul (AbsoluteGaloisGroup K) D]

theorem cofinalCore (fin : ∀ (B : Finset (Places K)) [DistribMulAction (GalS K B) D] [ContinuousSMul (GalS K B) D],
    (∀ v : Places K, (Nat.card D : 𝓞 K) ∈ v.asIdeal → v ∈ B) → Finite (H1 (GalS K B) D)) (pt : stageSeparation e A D p)
    (hz : ∀ y : shaOne (absoluteLoc K e) D, y.val=0) :
    ∀ x : shaTwo (absoluteLoc K e) A, x.val=0 := by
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
  obtain ⟨R,cr,a⟩ := actionStage A C
  intro x
  obtain ⟨z,rfl⟩ := projectsOnto e A x
  obtain ⟨U,ru,f,cf,hf⟩ := eventuallyStaged e R A z
  have cu := cr.trans ru
  have bu := bc.trans cu
  obtain ⟨au,ca,ha⟩ := a U ru
  obtain ⟨du,cd,hd⟩ := d U bu
  have h : (B:Set _) ⊆ (↑U : Set (Places K)) := bu
  have agree (g : GalS K U) (y : D) : transition K h g • y = g • y := by
    obtain ⟨g,rfl⟩ := (restrictionQuotient K (↑U)).surjective g
    change transition K h (stageProj U g) • y = stageProj U g • y
    rw [stageSquare bu,hb,hd]
  obtain ⟨iso⟩ := stable (↑U) cu h agree
  obtain ⟨w,_,hw⟩ := descendCycle (stageProj U) ha
    ((restrictionQuotient K (↑U)).surjective) z.val f cf hf
  have mem : H2pi _ A w ∈ shaTwo (selectedLoc e (↑U)) A :=
    (stageAbsoluteSha e (↑U) ha _) (hw.symm ▸ z.property)
  obtain ⟨j,inj⟩ := hP U (pb.trans bu) ha hd
  have zero : (⟨H2pi _ A w,mem⟩ : shaTwo (selectedLoc e (↑U)) A) = 0 := by
    apply inj
    rw [map_zero]
    ext y
    have zy : y = 0 := iso.injective ((show iso y = 0 from Subtype.ext (hz _)).trans iso.map_zero.symm)
    rw [zy,map_zero];rfl
  change H2pi _ A z.val=0
  rw [← hw,show H2pi _ A w=0 from congrArg Subtype.val zero,map_zero]
end
noncomputable section
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] (e : placeEmbeddings K.1)
variable (A D : Type) [AddCommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (AbsoluteGaloisGroup K.1) A] [ContinuousSMul (AbsoluteGaloisGroup K.1) A]
    [AddCommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    [DistribMulAction (AbsoluteGaloisGroup K.1) D] [ContinuousSMul (AbsoluteGaloisGroup K.1) D]

theorem cofinalSeparation (pt : stageSeparation e A D p)
    (hz : ∀ y : shaOne (absoluteLoc K.1 e) D, y.val=0) :
    ∀ x : shaTwo (absoluteLoc K.1 e) A, x.val=0 := by
  exact cofinalCore e A D (fun B _ _ => finiteStageOne B D) pt hz
end
end PhaseTwenty
#check @PhaseTwenty.finiteStageOne
#print axioms PhaseTwenty.finiteStageOne
#check @PhaseTwenty.cofinalCore
#print axioms PhaseTwenty.cofinalCore
#check @PhaseTwenty.cofinalSeparation
#print axioms PhaseTwenty.cofinalSeparation
