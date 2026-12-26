import Cofinal20
set_option linter.all false
set_option maxHeartbeats 1300000
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G]
    {k : Type} [Field k] {A : Type} [AddCommGroup A] [Module k A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A] [SMulCommClass G k A]
theorem centralScalarPrincipal (z : G) (central : ∀ g, z*g=g*z) (c : k) (nc : c≠1)
    (scalar : ∀ a : A,z • a=c • a) (f : Z1 G A) :
    ∃ a : A, ∀ g, f.val g=g • a-a := by
  let d := c-1
  have nd : d≠0 := sub_ne_zero.mpr nc
  refine ⟨d⁻¹ • f.val z,fun g => ?_⟩
  have coc := (mem_Z1_iff.mp f.property).2
  have eq := (coc z g).symm.trans ((congrArg f.val (central g)).trans (coc g z))
  rw [scalar] at eq
  have step : d • f.val g=g • f.val z-f.val z := by
    dsimp [d];rw [sub_smul,one_smul];exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm,add_left_comm,add_assoc] using eq)
  rw [smul_comm g,← smul_sub,← step,smul_smul,inv_mul_cancel₀ nd,one_smul]
theorem centralScalarHOne (z : G) (central : ∀ g, z*g=g*z) (c : k) (nc : c≠1)
    (scalar : ∀ a : A,z • a=c • a) (x : H1 G A) : x=0 := by
  obtain ⟨f,hf⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨u,hu⟩ := centralScalarPrincipal z central c nc scalar f
  exact hf ▸ H1pi_eq_zero_iff.mpr (mem_B1_iff.mpr ⟨u,fun g => (hu g).symm⟩)
end
end MasseyResearch

open TauCeti IntermediateField
namespace MasseyResearch
noncomputable section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable (E F : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    [FiniteDimensional K F] [IsGalois K F]
def restrictNormalHomSupProd :
    Gal(↥(E ⊔ F : IntermediateField K Ω)/K) →* (E ≃ₐ[K] E) × (F ≃ₐ[K] F) := by
  let J := E ⊔ F
  letI : Algebra E J := (inclusion (show E≤J from le_sup_left)).toAlgebra
  letI : Algebra F J := (inclusion (show F≤J from le_sup_right)).toAlgebra
  letI : IsScalarTower K E J := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K F J := IsScalarTower.of_algebraMap_eq' rfl
  exact (AlgEquiv.restrictNormalHom E).prod (AlgEquiv.restrictNormalHom F)

theorem prodSquare (g : Gal(Ω/K)) :
    restrictNormalHomSupProd E F (AlgEquiv.restrictNormalHom ↥(E ⊔ F : IntermediateField K Ω) g) =
    (AlgEquiv.restrictNormalHom E g,AlgEquiv.restrictNormalHom F g) := by
  let J := E ⊔ F
  letI : Algebra E J := (inclusion (show E≤J from le_sup_left)).toAlgebra
  letI : Algebra F J := (inclusion (show F≤J from le_sup_right)).toAlgebra
  letI : IsScalarTower E J Ω := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower F J Ω := IsScalarTower.of_algebraMap_eq' rfl
  exact Prod.ext (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E J g).symm
    (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply F J g).symm

variable [IsGalois K Ω]
theorem restrictNormalHomSupProd_injective : Function.Injective (restrictNormalHomSupProd E F) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω x
  rw [prodSquare] at hx
  change g ∈ (AlgEquiv.restrictNormalHom ↥(E ⊔ F : IntermediateField K Ω)).ker
  rw [IntermediateField.restrictNormalHom_ker,fixingSubgroup_sup]
  exact ⟨(E.restrictNormalHom_ker ▸ (show g ∈ (AlgEquiv.restrictNormalHom E).ker from congrArg Prod.fst hx)),
    (F.restrictNormalHom_ker ▸ (show g ∈ (AlgEquiv.restrictNormalHom F).ker from congrArg Prod.snd hx))⟩

def disjointGaloisProduct (ld : E.LinearDisjoint F) :
    ((E ⊔ F : IntermediateField K Ω) ≃ₐ[K] (E ⊔ F : IntermediateField K Ω)) ≃*
      (E ≃ₐ[K] E) × (F ≃ₐ[K] F) :=
  MulEquiv.ofBijective (restrictNormalHomSupProd E F) <| (Nat.bijective_iff_injective_and_card _).mpr
    ⟨restrictNormalHomSupProd_injective E F,by
      rw [Nat.card_prod,IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank]
      exact ld.finrank_sup⟩
variable {p : ℕ} [Fact p.Prime] {ζ : F} (prim : IsPrimitiveRoot ζ p) (gen : adjoin K {ζ} = ⊤)
include gen in
theorem faithfulRootAction : Function.Injective (prim.autToPow K) := by
  intro x y same;apply AlgEquiv.ext;intro a
  have agree : x ζ=y ζ := (prim.autToPow_spec K x).symm.trans ((congrArg (fun u : (ZMod p)ˣ => ζ^(u.val.val)) same).trans (prim.autToPow_spec K y))
  have mem : a∈adjoin K {ζ} := gen ▸ trivial
  induction mem using IntermediateField.adjoin_induction with
  | mem z hz => simpa using (Set.mem_singleton_iff.mp hz ▸ agree)
  | algebraMap z => rw [AlgEquiv.commutes,AlgEquiv.commutes]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | inv a _ ha => rw [map_inv₀,map_inv₀,ha]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
include prim gen in
theorem cyclotomicDegreeDivides : Module.finrank K F ∣ p-1 := by
  have div := Subgroup.card_dvd_of_injective (prim.autToPow K) (faithfulRootAction F prim gen)
  rwa [IsGalois.card_aut_eq_finrank,Nat.card_units,Nat.card_eq_fintype_card,ZMod.card] at div
include prim gen in
theorem pFieldCyclotomicDisjoint (pg : IsPGroup p (E ≃ₐ[K] E)) : E.LinearDisjoint F := by
  obtain ⟨d,hd⟩ := pg.exists_card_eq
  apply IntermediateField.LinearDisjoint.of_finrank_coprime
  rw [← IsGalois.card_aut_eq_finrank,hd]
  exact ((Nat.coprime_self_sub_right (Fact.out : Nat.Prime p).one_le).mpr (Nat.coprime_one_right p)).pow_left d |>.of_dvd_right (cyclotomicDegreeDivides F prim gen)
end
end MasseyResearch

open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
theorem rootKilled (x : rootModule p F) : p • x=0 := by
  apply Additive.toMul.injective;apply Subtype.ext
  exact (mem_rootsOfUnity _ _).mp x.toMul.property
variable (K H : Type) [Field K] [Algebra K F] [Group H]
variable (M : Type) [AddCommGroup M] [DistribMulAction H M]
attribute [local instance] rootProductAction domainProductAction
local instance dualScalars : Module (ZMod p) (productCartier p F K H M) :=
  AddCommGroup.zmodModule (InternalHom.nsmul_eq_zero (rootKilled p F))
local instance dualCommute : SMulCommClass (rootProduct F K H) (ZMod p) (productCartier p F K H M) where
  smul_comm g c x := ZMod.map_smul (⟨⟨fun y : productCartier p F K H M => g • y,smul_zero g⟩,smul_add g⟩ : productCartier p F K H M →+ productCartier p F K H M) c x
variable {ζ : F} (prim : IsPrimitiveRoot ζ p)
theorem rootProductPower (σ : F ≃ₐ[K] F) (x : rootModule p F) :
    ((1,σ) : rootProduct F K H) • x=(prim.autToPow K σ).val.val • x := by
  apply Additive.toMul.injective;apply Subtype.ext;apply Units.ext
  change σ (x.toMul.val.val)=x.toMul.val.val^_
  obtain ⟨j,_,eq⟩ := prim.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp x.toMul.property)
  rw [← eq,map_pow,← prim.autToPow_spec K σ,pow_right_comm]
local instance cartierContinuous [TopologicalSpace (rootProduct F K H)] [DiscreteTopology (rootProduct F K H)] :
    ContinuousSMul (rootProduct F K H) (productCartier p F K H M) :=
  ⟨continuous_of_discreteTopology⟩
theorem cartierProductHOne [TopologicalSpace (rootProduct F K H)] [DiscreteTopology (rootProduct F K H)]
    (faith : Function.Injective (prim.autToPow K)) (σ : F ≃ₐ[K] F) (nz : σ≠1)
    (x : H1 (rootProduct F K H) (productCartier p F K H M)) : x=0 := by
  let z : rootProduct F K H := (1,σ)
  let c : ZMod p := (prim.autToPow K σ).val
  have nc : c≠1 := fun h => nz (faith (by rw [map_one];exact Units.ext h))
  apply centralScalarHOne z _ c nc _ x
  · intro g;apply Prod.ext
    · simp [z]
    · apply faith;simp [z,mul_comm]
  · intro f
    have ns : c • f=c.val • f := by conv_lhs => rw [← ZMod.natCast_zmod_val c,Nat.cast_smul_eq_nsmul]
    rw [ns];apply InternalHom.ext;apply AddMonoidHom.ext;intro m
    change z • f.toAddMonoidHom ((1:H)⁻¹ • m)=c.val • f.toAddMonoidHom m
    rw [inv_one,one_smul];exact rootProductPower p F K H prim σ _
end
end MasseyResearch

open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable (K : Type) [Field K] [NumberField K]
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [IsGalois K E]
theorem finiteGaloisProjectionSurjective : Function.Surjective (finiteGaloisProjection K E) :=
  AlgEquiv.restrictNormalHom_surjective (SeparableClosure K)
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology IntermediateField
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
theorem productRestriction (L F : fieldStage K) (ld : L.toIntermediateField.LinearDisjoint F.toIntermediateField) (g : AbsoluteGaloisGroup K) :
    disjointGaloisProduct L.toIntermediateField F.toIntermediateField ld (finiteGaloisProjection K (L⊔F).toIntermediateField g) =
    (finiteGaloisProjection K L.toIntermediateField g,finiteGaloisProjection K F.toIntermediateField g) := by
  exact prodSquare L.toIntermediateField F.toIntermediateField g
variable (E F : fieldStage K)
variable {ζ : F} (prim : IsPrimitiveRoot ζ p) (gen : adjoin K {ζ}=⊤)
include prim gen in
theorem jointProjectionOnto (pg : IsPGroup p (E ≃ₐ[K] E)) : Function.Surjective (jointProjection E F) := by
  let ld := pFieldCyclotomicDisjoint E.toIntermediateField F.toIntermediateField prim gen pg
  let r := disjointGaloisProduct E.toIntermediateField F.toIntermediateField ld
  intro u;obtain ⟨g,hg⟩ := finiteGaloisProjectionSurjective K (E⊔F).toIntermediateField (r.symm u)
  exact ⟨g,(productRestriction E F ld g).symm.trans ((congrArg r hg).trans (r.apply_symm_apply u))⟩
include prim in
theorem nontrivialCyclotomic (no : ¬hasRoots K p) : ∃ σ : F ≃ₐ[K] F, σ≠1 := by
  by_contra! one
  haveI : Subsingleton (F ≃ₐ[K] F) := ⟨fun x y => (one x).trans (one y).symm⟩
  have deg : Module.finrank K F=1 := (IsGalois.card_aut_eq_finrank K F).symm.trans (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩)
  obtain ⟨x,hx⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp deg).2 ζ
  exact no ⟨x,(IsPrimitiveRoot.map_iff_of_injective (algebraMap K F).injective).mp (hx ▸ prim)⟩
end
end MasseyResearch
open TauCeti IntermediateField
namespace MasseyResearch
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
theorem chooseCyclotomicField :
    ∃ (F : fieldStage K) (ζ : F),IsPrimitiveRoot ζ p ∧ adjoin K {ζ}=⊤ := by
  let L := CyclotomicField p K
  letI : IsCyclotomicExtension {p} K L := CyclotomicField.isCyclotomicExtension p K
  letI := IsCyclotomicExtension.isSeparable {p} K L
  let i : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  obtain ⟨u,hu⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot K L (Set.mem_singleton p) (NeZero.ne p)
  let x := i u
  have hx : IsPrimitiveRoot x p := hu.map_of_injective i.injective
  let F := adjoin K {x}
  haveI : IsCyclotomicExtension {p} K F := (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin p K (SeparableClosure K) F hx).mpr rfl
  haveI : IsGalois K F := IsCyclotomicExtension.isGalois {p} K F
  haveI : FiniteDimensional K F := IsCyclotomicExtension.finiteDimensional {p} K F
  let z : F := ⟨x,subset_adjoin K _ (Set.mem_singleton _)⟩
  have hz : IsPrimitiveRoot z p := (IsPrimitiveRoot.map_iff_of_injective F.val.injective).mp hx
  refine ⟨⟨F⟩,z,hz,?_⟩
  exact IntermediateField.adjoin_eq_top_of_algebra K _ (IsCyclotomicExtension.adjoin_primitive_root_eq_top (A:=K) hz)
end
end MasseyResearch

#check @MasseyResearch.centralScalarPrincipal
#print axioms MasseyResearch.centralScalarPrincipal
#check @MasseyResearch.centralScalarHOne
#print axioms MasseyResearch.centralScalarHOne
#check @MasseyResearch.disjointGaloisProduct
#print axioms MasseyResearch.disjointGaloisProduct
#check @MasseyResearch.faithfulRootAction
#print axioms MasseyResearch.faithfulRootAction
#check @MasseyResearch.cyclotomicDegreeDivides
#print axioms MasseyResearch.cyclotomicDegreeDivides
#check @MasseyResearch.pFieldCyclotomicDisjoint
#print axioms MasseyResearch.pFieldCyclotomicDisjoint
#check @MasseyResearch.rootProductPower
#print axioms MasseyResearch.rootProductPower
#check @MasseyResearch.cartierProductHOne
#print axioms MasseyResearch.cartierProductHOne
#check @MasseyResearch.productRestriction
#print axioms MasseyResearch.productRestriction
#check @MasseyResearch.jointProjectionOnto
#print axioms MasseyResearch.jointProjectionOnto
#check @MasseyResearch.nontrivialCyclotomic
#print axioms MasseyResearch.nontrivialCyclotomic
#check @MasseyResearch.chooseCyclotomicField
#print axioms MasseyResearch.chooseCyclotomicField
#check @MasseyResearch.prodSquare
#print axioms MasseyResearch.prodSquare
