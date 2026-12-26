import Results21
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
open MasseyResearch PhaseSeventeen NumberField
namespace MasseyProducts
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => Multiplicative (ZMod p)

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => SeparableClosure K
local notation "Stage" => MasseyResearch.fieldStage K
variable (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

open IntermediateField
theorem liftFix (L E : Stage) (dis : L.toIntermediateField ⊓ E.toIntermediateField=⊥) (x : E ≃ₐ[K] E) :
    ∃ g : AbsoluteGaloisGroup K,g ∈ L.toIntermediateField.fixingSubgroup ∧ finiteProj E g=x := by
  let H := L.toIntermediateField.fixingSubgroup.map (finiteProj E).toMonoidHom
  have fix : fixedField H = ⊥ := by
    apply bot_unique
    intro a ha
    have al : a.val∈L.toIntermediateField := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L.toIntermediateField]
      intro g
      let t : H := ⟨finiteProj E g.val,⟨g.val,g.property,rfl⟩⟩
      have eq : finiteProj E g.val a=a := ha t
      exact (AlgEquiv.restrictNormal_commutes g.val E a).symm.trans (congrArg Subtype.val eq)
    have both : a.val∈L.toIntermediateField ⊓ E.toIntermediateField := ⟨al,a.property⟩
    rw [dis,IntermediateField.mem_bot] at both
    obtain ⟨k,hk⟩ := both
    exact IntermediateField.mem_bot.mpr ⟨k,Subtype.ext hk⟩
  have top : H=⊤ := by
    have eq : (fixedField H).fixingSubgroup=H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H,Set.Finite.isClosed (Set.toFinite _)⟩
    rw [← eq,fix,fixingSubgroup_bot]
  exact show x∈H from top.symm ▸ Subgroup.mem_top x

theorem arbitraryRestriction (E : IntermediateField K Ω) :
    ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure E, ∀ g : AbsoluteGaloisGroup K,
      (∃ u,absoluteGaloisGroupMap τ u=g) ↔ g ∈ E.fixingSubgroup := by
  let S := SeparableClosure K
  haveI : IsAlgClosure E S := ⟨inferInstance,inferInstance⟩
  let c := IsAlgClosure.equiv E S (SeparableClosure E)
  let τ := c.toAlgHom.restrictScalars K
  refine ⟨τ,fun g => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨u,rfl⟩ x hx
    apply c.injective
    change τ (absoluteGaloisGroupMap τ u (algebraMap E S ⟨x,hx⟩)) = c (algebraMap E S ⟨x,hx⟩)
    rw [absoluteGaloisGroupMap_commutes]
    change u (c _) = _
    rw [AlgEquiv.commutes,AlgEquiv.commutes]
  · intro fix
    let y : S ≃ₐ[E] S := { g.toRingEquiv with commutes' := fun x => fix x.val x.property }
    refine ⟨(c.symm.trans y).trans c,?_⟩
    apply AlgEquiv.ext
    intro x
    apply τ.injective
    change τ (absoluteGaloisGroupMap τ _ x) = τ (g x)
    rw [absoluteGaloisGroupMap_commutes]
    change c (y (c.symm (c x))) = c (y x)
    rw [AlgEquiv.symm_apply_apply]

theorem intermediateCyclic (L E : Stage) (dis : L.toIntermediateField ⊓ E.toIntermediateField=⊥)
    (x : E ≃ₐ[K] E) :
    ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧ L.toIntermediateField ≤ M ∧
      ∃ i : SeparableClosure K →ₐ[K] SeparableClosure M,
        (∀ g, finiteProj E (absoluteGaloisGroupMap i g)∈Subgroup.zpowers x) ∧
        ∃ g, finiteProj E (absoluteGaloisGroupMap i g)=x := by
  let H := L.toIntermediateField.fixingSubgroup ⊓ (Subgroup.zpowers x).comap (finiteProj E).toMonoidHom
  have op : IsOpen (H : Set (AbsoluteGaloisGroup K)) :=
    ((InfiniteGalois.isOpen_iff_finite L.toIntermediateField).mpr inferInstance).inter
      ((isOpen_discrete (Subgroup.zpowers x : Set (E ≃ₐ[K] E))).preimage (finiteProj E).continuous)
  let M := fixedField H
  have fix : M.fixingSubgroup=H := InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen op⟩
  have fin : FiniteDimensional K M := (InfiniteGalois.isOpen_iff_finite M).mp
    (by rw [show M.fixingSubgroup.carrier=(H : Set _) from congrArg SetLike.coe fix];exact op)
  obtain ⟨i,hi⟩ := arbitraryRestriction M
  refine ⟨M,fin,(IntermediateField.le_iff_le _ _).mpr inf_le_left,i,?_,?_⟩
  · intro g
    have hh : absoluteGaloisGroupMap i g ∈ H := fix ▸ (hi _).mp ⟨g,rfl⟩
    exact hh.2
  · obtain ⟨g,hg,he⟩ := liftFix L E dis x
    obtain ⟨u,hu⟩ := (hi g).mpr (by rw [fix]; exact ⟨hg,show finiteProj E g∈Subgroup.zpowers x from he.symm ▸ Subgroup.mem_zpowers x⟩)
    exact ⟨u,(congrArg (finiteProj E) hu).trans he⟩
end
end MasseyProducts
#check @MasseyProducts.liftFix
#print axioms MasseyProducts.liftFix
#check @MasseyProducts.arbitraryRestriction
#print axioms MasseyProducts.arbitraryRestriction
#check @MasseyProducts.intermediateCyclic
#print axioms MasseyProducts.intermediateCyclic
