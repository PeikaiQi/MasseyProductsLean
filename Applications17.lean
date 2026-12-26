import Split17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.Global GroundTheory.Global.IdeleGroup NumberField IsDedekindDomain TauCeti.ContCohomology TauCeti.RestrictedRamification MasseyResearch Filter
open scoped Topology

open TauCeti IntermediateField
namespace PhaseSeventeen
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
abbrev pStage := {F : fieldStage K // IsPGroup p (F ≃ₐ[K] F)}
theorem compositumPGroup (E F : pStage (K:=K) (p:=p)) :
    IsPGroup p (↥(E.val⊔F.val : fieldStage K) ≃ₐ[K] ↥(E.val⊔F.val : fieldStage K)) := by
  obtain ⟨a,ha⟩ := E.property.exists_card_eq
  obtain ⟨b,hb⟩ := F.property.exists_card_eq
  have prod : IsPGroup p ((E.val ≃ₐ[K] E.val) × (F.val ≃ₐ[K] F.val)) :=
    IsPGroup.of_card (n:=a+b) (by rw [Nat.card_prod,ha,hb,pow_add])
  let J := E.val.toIntermediateField ⊔ F.val.toIntermediateField
  letI : Algebra E.val J := (inclusion (show E.val.toIntermediateField≤J from le_sup_left)).toAlgebra
  letI : Algebra F.val J := (inclusion (show F.val.toIntermediateField≤J from le_sup_right)).toAlgebra
  letI : IsScalarTower E.val J (SeparableClosure K) := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower F.val J (SeparableClosure K) := IsScalarTower.of_algebraMap_eq' rfl
  let f : Gal(J/K) →* Gal(E.val/K) × Gal(F.val/K) :=
    (AlgEquiv.restrictNormalHom E.val).prod (AlgEquiv.restrictNormalHom F.val)
  apply prod.of_injective f
  apply (injective_iff_map_eq_one f).mpr
  intro x hx
  have sur : Function.Surjective (AlgEquiv.restrictNormalHom J : Gal(SeparableClosure K/K) →* Gal(J/K)) :=
    AlgEquiv.restrictNormalHom_surjective _
  obtain ⟨g,rfl⟩ := sur x
  have h : g ∈ J.fixingSubgroup := by
    unfold J
    rw [fixingSubgroup_sup]
    constructor
    · rw [← IntermediateField.restrictNormalHom_ker]
      exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E.val J g).trans (congrArg Prod.fst hx)
    · rw [← IntermediateField.restrictNormalHom_ker]
      exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply F.val J g).trans (congrArg Prod.snd hx)
  rw [← J.restrictNormalHom_ker] at h
  exact h
theorem coprimeMaximalPIntersection (L : fieldStage K) (hp : ¬p ∣ Module.finrank K L) :
    L.toIntermediateField ⊓ maximalPExtension K p=⊥ := by
  let B : fieldStage K := ⊥
  have deg : Module.finrank K B=1 := IntermediateField.finrank_bot
  haveI : Nonempty (pStage (K:=K) (p:=p)) := ⟨⟨B,IsPGroup.of_card (n:=0) (by rw [IsGalois.card_aut_eq_finrank,deg,pow_zero])⟩⟩
  let f := fun E : pStage (K:=K) (p:=p) => E.val.toIntermediateField
  have dir : Directed (· ≤ ·) f := fun E F => ⟨⟨E.val⊔F.val,compositumPGroup E F⟩,le_sup_left,le_sup_right⟩
  apply le_antisymm _ bot_le
  intro x hx
  have hx' : x∈((iSup f : IntermediateField K (SeparableClosure K)):Set (SeparableClosure K)) := hx.2
  rw [coe_iSup_of_directed dir] at hx'
  obtain ⟨E,he⟩ := Set.mem_iUnion.mp hx'
  obtain ⟨a,ha⟩ := E.property.exists_card_eq
  have ld : L.toIntermediateField.LinearDisjoint E.val.toIntermediateField := by
    apply IntermediateField.LinearDisjoint.of_finrank_coprime
    rw [← IsGalois.card_aut_eq_finrank K E.val,ha]
    exact (((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr hp).symm.pow_right a)
  rw [← ld.inf_eq_bot];exact ⟨hx.1,he⟩
end

end PhaseSeventeen

namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K]
def logDirichletDensity (S : Set (Places K)) (δ : ℝ) : Prop :=
  Tendsto (fun s : ℝ => (∑' v : S,(primeNorm v.val : ℝ)^(-s)) / Real.log ((s-1)⁻¹))
    (𝓝[>] 1) (𝓝 δ)
end MasseyResearch

namespace PhaseSeventeen
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
theorem densityEquivalence (S : Set (Places K)) (δ : ℝ) :
    S.HasDirichletDensity δ ↔ logDirichletDensity S δ := by
  have un := tendsto_primeIdealZetaSum_univ_div_neg_log K
  unfold Set.HasDirichletDensity logDirichletDensity
  simp only [Real.log_inv]
  constructor
  · intro h
    have prod := h.mul un
    rw [mul_one] at prod
    apply prod.congr'
    filter_upwards [(tendsto_primeIdealZetaSum_univ_atTop K).eventually_gt_atTop 0] with s hs
    change S.primeIdealZetaSum s / (Set.univ : Set (Places K)).primeIdealZetaSum s *
        ((Set.univ : Set (Places K)).primeIdealZetaSum s / -Real.log (s-1)) = S.primeIdealZetaSum s / -Real.log (s-1)
    rw [← mul_div_assoc,div_mul_cancel₀ _ hs.ne']
  · intro h
    have div := h.div un one_ne_zero
    rw [div_one] at div
    apply div.congr'
    filter_upwards [tendsto_neg_log_sub_one_atTop.eventually_gt_atTop 0] with s hs
    change S.primeIdealZetaSum s / -Real.log (s-1) /
        ((Set.univ : Set (Places K)).primeIdealZetaSum s / -Real.log (s-1)) = S.primeIdealZetaSum s / (Set.univ : Set (Places K)).primeIdealZetaSum s
    exact div_div_div_cancel_right₀ hs.ne' _ _

theorem primeToPSplitting [DecidableEq (Places K)] (par : Odd p ∨ IsTotallyComplex K) (roots : hasRoots K p)
    (L : fieldStage K) (hp : ¬p ∣ Module.finrank K L)
    (S : Set (Places K)) (base : ↑(primesOverP K p) ⊆ S)
    (contain : {v : Places K | SplitsCompletely L v} ⊆ S) :
    logDirichletDensity {v : Places K | SplitsCompletely L v} (1/(Module.finrank K L:ℝ)) ∧
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  obtain ⟨d,van⟩ := splittingVanishing L (coprimeMaximalPIntersection L hp) par roots S base contain
  exact ⟨(densityEquivalence _ _).mp d,van⟩
end PhaseSeventeen
#check @PhaseSeventeen.compositumPGroup
#print axioms PhaseSeventeen.compositumPGroup
#check @PhaseSeventeen.coprimeMaximalPIntersection
#print axioms PhaseSeventeen.coprimeMaximalPIntersection
#check @MasseyResearch.logDirichletDensity
#print axioms MasseyResearch.logDirichletDensity
#check @PhaseSeventeen.densityEquivalence
#print axioms PhaseSeventeen.densityEquivalence
#check @PhaseSeventeen.primeToPSplitting
#print axioms PhaseSeventeen.primeToPSplitting
