import Applications17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : Type} [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X] [DistribMulAction G X] [ContinuousSMul G X]
    [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] [DistribMulAction G Y] [ContinuousSMul G Y]
    [AddCommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z] [DistribMulAction G Z] [ContinuousSMul G Z]
    (S : DiscreteShortExact G X Y Z) (u : Y) (gen : ∀ z : Z, ∃ n : ℕ, z=n • S.proj u)
    (γ : Z1 G X) (boundary : ∀ g, S.incl (γ.val g)=g • u-u)
    {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
variable {J : Type} {H : J → Type} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)] [∀ j, IsTopologicalGroup (H j)]
    (φ : ∀ j, H j →ₜ* G)
include gen boundary in

theorem boundaryKernel (x : H1 G X)
    (hx : explicitCoeff1 G _ S.inclDistribMulActionHom continuous_of_discreteTopology x=0) :
    ∃ n : ℕ,x=n • H1pi G X γ := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [explicitCoeff1_mk,H1pi_eq_zero_iff,mem_B1_iff] at hx
  obtain ⟨v,hv⟩ := hx
  obtain ⟨n,hn⟩ := gen (S.proj v)
  have hz : S.proj (v-n • u)=0 := by rw [map_sub,map_nsmul,hn,sub_self]
  obtain ⟨w,hw⟩ := (S.exact _).mp hz
  refine ⟨n,sub_eq_zero.mp ?_⟩
  change H1pi G X f - n • H1pi G X γ = 0
  rw [← map_nsmul,← map_sub]
  change ((f-n • γ : Z1 G X) : H1 G X)=0
  rw [H1pi_eq_zero_iff,mem_B1_iff]
  refine ⟨w,fun g => (S.incl_injective ?_).symm⟩
  change S.incl (f.val g-n • γ.val g)=S.incl (g • w-w)
  rw [map_sub,map_nsmul,boundary,map_sub,S.incl_equivariant,hw]
  simp only [nsmul_sub,smul_sub,smul_comm g n]
  have ev : S.incl (f.val g)=g • v-v := (hv g).symm
  rw [ev];abel

theorem mapVanishing (r : L →ₜ* G) (x : H1 G X)
    (zero : localRestrictionOne r x=0) :
    localRestrictionOne r (explicitCoeff1 G _ S.inclDistribMulActionHom continuous_of_discreteTopology x)=0 := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,hv⟩ := (restrictedClassZero r f).mp zero
  rw [explicitCoeff1_mk]
  apply (restrictedClassZero r _).mpr
  refine ⟨S.incl v,fun g => ?_⟩
  change S.incl (f.val (r g))=r g • S.incl v - S.incl v
  rw [hv g,map_sub,S.incl_equivariant]

variable {p : ℕ} [Fact p.Prime]
include gen boundary in
theorem obstructionCokernel (ann : ∀ x : X,p • x=0) (hasse : ∀ z : shaOne φ Z,z.val=0) :
  letI : Module (ZMod p) (H1 G X) := exponentHOneModule X ann
  letI (j : J) := restrictAction X (φ j)
  letI (j : J) : ContinuousSMul (H j) X :=
    ⟨(continuous_smul (M:=G) (X:=X)).comp (((φ j).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let T (j : J) := H1 (H j) X
  letI (j : J) : Module (ZMod p) (T j) := exponentHOneModule X ann
  let loc (j : J) : H1 G X →ₗ[ZMod p] T j :=
    {localRestrictionOne (M:=X) (φ j) with map_smul' := ZMod.map_smul (localRestrictionOne (M:=X) (φ j))}
  Nonempty (obstructionSpace loc (H1pi G X γ) ≃+
    (↥(shaOne φ Y) ⧸ (pushShaOne φ S.inclDistribMulActionHom).range)) := by
  letI : Module (ZMod p) (H1 G X) := exponentHOneModule X ann
  letI (j : J) := restrictAction X (φ j)
  letI (j : J) : ContinuousSMul (H j) X :=
    ⟨(continuous_smul (M:=G) (X:=X)).comp (((φ j).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let T (j : J) := H1 (H j) X
  letI (j : J) : Module (ZMod p) (T j) := exponentHOneModule X ann
  let loc (j : J) : H1 G X →ₗ[ZMod p] T j :=
    {localRestrictionOne (M:=X) (φ j) with map_smul' := ZMod.map_smul (localRestrictionOne (M:=X) (φ j))}
  let e := H1pi G X γ
  let i := explicitCoeff1 G _ S.inclDistribMulActionHom continuous_of_discreteTopology
  let a := pushShaOne φ S.inclDistribMulActionHom
  have kill : i e = 0 := by
    change explicitCoeff1 G X S.inclDistribMulActionHom _ (γ : H1 G X)=0
    rw [explicitCoeff1_mk,H1pi_eq_zero_iff,mem_B1_iff]
    exact ⟨u,fun g => (boundary g).symm⟩
  have old (x : H1 G X) : x ∈ shaSpace loc ↔ x ∈ shaOne φ X := by
    rw [mem_shaSpace,shaOne,AddSubgroup.mem_iInf]
    rfl
  have lands (x : localLines loc e) : i x.val ∈ shaOne φ Y := by
    apply AddSubgroup.mem_iInf.mpr
    intro j
    have h : loc j x.val ∈ Submodule.span (ZMod p) {loc j e} :=
      Submodule.mem_span_singleton.mpr ((mem_localLines loc).mp x.property j)
    obtain ⟨m,eq⟩ := spanSingletonAsMultiples.mp h
    have hh : localRestrictionOne (φ j) (x.val-m • e)=0 := by
      rw [map_sub,map_nsmul,sub_eq_zero];exact eq
    have z : localRestrictionOne (φ j) (i (x.val-m • e))=0 := mapVanishing S (φ j) _ hh
    rw [map_sub,map_nsmul,kill,nsmul_zero,sub_zero] at z
    exact z
  let f : ↥(localLines loc e) →+ ↥(shaOne φ Y) := (i.comp (localLines loc e).toAddSubgroup.subtype).codRestrict _ lands
  have sur : Function.Surjective f := by
    intro y
    have zero : y.val ∈ (explicitCoeff1 G _ S.projDistribMulActionHom continuous_of_discreteTopology).ker :=
      hasse (pushShaOne φ S.projDistribMulActionHom y)
    rw [← S.explicitLongExact_H1B] at zero
    obtain ⟨x,hx⟩ := zero
    have eq : i x=y.val := hx
    refine ⟨⟨x,?_⟩,Subtype.ext eq⟩
    apply (mem_localLines loc).mpr
    intro j
    apply Submodule.mem_span_singleton.mp
    apply spanSingletonAsMultiples.mpr
    exact preimageLocallyMultiple S u gen γ boundary (φ j) x (by
      change localRestrictionOne (φ j) (i x)=0
      rw [eq];exact AddSubgroup.mem_iInf.mp y.property j)
  let q := (QuotientAddGroup.mk' a.range).comp f
  have onto : Function.Surjective q := (QuotientAddGroup.mk'_surjective _).comp sur
  have ker : q.ker = ((lineDen loc e).comap (localLines loc e).subtype).toAddSubgroup := by
    ext x
    change QuotientAddGroup.mk (f x) = (0 : ↥(shaOne φ Y) ⧸ a.range) ↔ x.val ∈ lineDen loc e
    rw [QuotientAddGroup.eq_zero_iff,lineDen,Submodule.mem_sup]
    constructor
    · rintro ⟨z,hz⟩
      have eq : i x.val=i z.val := congrArg Subtype.val hz.symm
      have h : i (x.val-z.val)=0 := by rw [map_sub,eq,sub_self]
      exact ⟨_,spanSingletonAsMultiples.mpr (boundaryKernel S u gen γ boundary _ h),z.val,(old _).mpr z.property,sub_add_cancel _ _⟩
    · rintro ⟨y,hy,z,hz,eq⟩
      obtain ⟨m,rfl⟩ := spanSingletonAsMultiples.mp hy
      refine ⟨⟨z,(old z).mp hz⟩,Subtype.ext ?_⟩
      change i z=i x.val
      rw [← eq,map_add,map_nsmul,kill,nsmul_zero,zero_add]
  have iso := QuotientAddGroup.quotientKerEquivOfSurjective q onto
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans iso⟩
end
end MasseyResearch
#check @MasseyResearch.boundaryKernel
#print axioms MasseyResearch.boundaryKernel
#check @MasseyResearch.mapVanishing
#print axioms MasseyResearch.mapVanishing
#check @MasseyResearch.obstructionCokernel
#print axioms MasseyResearch.obstructionCokernel
