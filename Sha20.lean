import Split20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem splitDescent {G H A : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [DiscreteTopology H]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [DistribMulAction H A]
    (q : G →ₜ* H) (sur : Function.Surjective q) (act : ∀ g (a : A), q g • a=g • a)
    (c : Z1 G A) (hk : ∀ g,q g=1 → c.val g=0) :
    ∃ b : Z1 H A,∀ g,b.val (q g)=c.val g := by
  have law := (mem_Z1_iff.mp c.property).2
  have fibers {g k : G} (eq : q g=q k) : c.val g=c.val k := by
    have hz : c.val (g⁻¹*k)=0 := hk _ (by rw [map_mul,map_inv,eq,inv_mul_cancel])
    have e := law g (g⁻¹*k)
    rw [mul_inv_cancel_left,hz,smul_zero,zero_add] at e;exact e.symm
  let s (x : H) := (sur x).choose
  let b (x : H) := c.val (s x)
  have qs (x) : q (s x)=x := (sur x).choose_spec
  have back (g) : b (q g)=c.val g := fibers (qs _)
  refine ⟨⟨b,mem_Z1_iff.mpr ⟨continuous_of_discreteTopology,?_⟩⟩,back⟩
  intro g k
  rw [← qs g,← qs k,← map_mul,back,back,back,law,act]
open IntermediateField
variable (E F : fieldStage K) {ζ : F} (prim : IsPrimitiveRoot ζ p) (gen : adjoin K {ζ}=⊤)
attribute [local instance] arithmeticCartierAction arithmeticCartierContinuous rootProductAction domainProductAction dualScalars cartierContinuous
variable (M : Type) [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (E ≃ₐ[K] E) M]
variable (e : placeEmbeddings K)
include prim gen in
theorem cyclotomicShaOneZero (no : ¬hasRoots K p) (pg : IsPGroup p (E ≃ₐ[K] E))
    (x : shaOne (absoluteLoc K e) (arithmeticCartier (p:=p) E F M)) : x.val=0 := by
  obtain ⟨f,hf⟩ := QuotientAddGroup.mk_surjective x.val
  have fx : H1pi _ _ f=x.val := hf
  have loc (j) : localRestrictionOne (absoluteLoc K e j) (H1pi _ _ f)=0 := by rw [fx];exact AddSubgroup.mem_iInf.mp x.property j
  let π := jointProjection E F
  have act (g) (a : arithmeticCartier (p:=p) E F M) : π g • a=g • a := rfl
  let L := E ⊔ F
  letI : NumberField L := NumberField.of_module_finite K L
  obtain ⟨τ,hτ⟩ := splittingRestriction L
  let ld := pFieldCyclotomicDisjoint E.toIntermediateField F.toIntermediateField prim gen pg
  have ker (g) : π g=1 ↔ finiteProj L g=1 := by
    let j := disjointGaloisProduct E.toIntermediateField F.toIntermediateField ld
    rw [← j.injective.eq_iff, map_one,show j (finiteProj L g)=π g from productRestriction E F ld g]
  have kill (g) (hg : π g=1) : f.val g=0 := by
    obtain ⟨u,rfl⟩ := (hτ g).mpr ((ker g).mp hg)
    apply vanishOver p e f (fun j => (restrictedClassZero _ _).mp (loc j)) τ _ u
    intro v a
    rw [← act,(ker _).mpr ((hτ _).mp ⟨v,rfl⟩),one_smul]
  obtain ⟨b,back⟩ := splitDescent π (jointProjectionOnto E F prim gen pg) act f kill
  obtain ⟨σ,nz⟩ := nontrivialCyclotomic F prim no
  have zero := cartierProductHOne p F K (E ≃ₐ[K] E) M prim (faithfulRootAction F.toIntermediateField prim gen) σ nz (H1pi _ _ b)
  obtain ⟨u,hu⟩ := mem_B1_iff.mp (H1pi_eq_zero_iff.mp zero)
  rw [← fx];apply H1pi_eq_zero_iff.mpr;apply mem_B1_iff.mpr
  exact ⟨u,fun g => (hu (π g)).trans (back g)⟩
end
end PhaseTwenty
#check @PhaseTwenty.splitDescent
#print axioms PhaseTwenty.splitDescent
#check @PhaseTwenty.cyclotomicShaOneZero
#print axioms PhaseTwenty.cyclotomicShaOneZero
