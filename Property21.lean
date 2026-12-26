import Fields21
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

variable {S : Set (Places K)} {B : Finset (Places K)}
theorem sameZero {G : Type} [Group G] {a b : G} (h : Subgroup.zpowers a = Subgroup.zpowers b)
    {Y : Type} [Group Y] (l : G →* Y) : l a=1 ↔ l b=1 := by
  change a∈l.ker ↔ b∈l.ker
  exact ⟨fun ha => (Subgroup.zpowers_le.mpr ha : Subgroup.zpowers a ≤ l.ker) (h.symm ▸ Subgroup.mem_zpowers b),
    fun hb => (Subgroup.zpowers_le.mpr hb : Subgroup.zpowers b ≤ l.ker) (h ▸ Subgroup.mem_zpowers a)⟩

theorem pairField (a b : globalChars p K B) :
    ∃ (E : Stage) (j : (E ≃ₐ[K] E) →* P × P),
      Function.Injective j ∧ GroundTheory.ProfCoh.IsUnramifiedOutside (↑B) E.toIntermediateField ∧
      ∀ g, j (finiteProj E g)=(Multiplicative.ofAdd (a.val (stageProj B g)),Multiplicative.ofAdd (b.val (stageProj B g))) := by
  let q := (charHom a).toMonoidHom.prod (charHom b).toMonoidHom
  let r : GalS K B →ₜ* q.range := ⟨q.rangeRestrict,((charHom a).continuous.prodMk (charHom b).continuous).subtype_mk _⟩
  have sur : Function.Surjective (stageProj B) := (restrictionQuotient K _).surjective
  obtain ⟨E,u,hu⟩ := PhaseTwenty.finiteQuotientField (r.comp (stageProj B)) (q.rangeRestrict_surjective.comp sur)
  refine ⟨E,q.range.subtype.comp u.toMonoidHom,Subtype.val_injective.comp u.injective,
    (supportIff E B).mpr ?_,fun g => congrArg Subtype.val (hu g)⟩
  intro g h eq
  apply u.injective
  exact (hu g).trans ((congrArg r eq).trans (hu h).symm)

theorem prescribed (prop : property13 τ p S) (bs : (↑B : Set _)⊆S)
    (a b : globalChars p K B) (g : GalS K B) (nb : b.val g≠0) :
    {v : Places K | v∈S ∧ v∉B ∧ (frobeniusValue τ B v a=0 ↔ a.val g=0) ∧ frobeniusValue τ B v b≠0}.Infinite := by
  obtain ⟨E,j,inj,unr,hj⟩ := pairField a b
  obtain ⟨x,rfl⟩ := (show Function.Surjective (stageProj B) from (restrictionQuotient K _).surjective) g
  have hr : rankLE p (E ≃ₐ[K] E) := ⟨j,inj⟩
  let y := finiteProj E x
  have ne : y≠1 := by
    intro h
    exact nb (congrArg Prod.snd ((hj x).symm.trans ((congrArg j h).trans j.map_one)))
  apply ((prop E hr ⟨B,bs,unr⟩ _ (lineCard hr ne)).sdiff B.finite_toSet).mono
  rintro v ⟨⟨sv,_,eq⟩,bv⟩
  have first := sameZero eq ((MonoidHom.fst P P).comp j)
  have second := sameZero eq ((MonoidHom.snd P P).comp j)
  simp only [MonoidHom.comp_apply,MonoidHom.coe_fst,MonoidHom.coe_snd,y,hj] at first second
  exact ⟨sv,bv,first,fun h => nb (second.mp h)⟩

theorem tests (prop : property13 τ p S) : rankTwoConditions (p:=p) τ S := by
  intro B _ bs
  constructor
  · intro a b ha hb
    obtain ⟨g,ua,ub⟩ := twoNonzero a b ha hb
    apply (prescribed τ prop bs a b g ub).mono
    rintro v ⟨sv,hv,h,l⟩
    exact ⟨sv,hv,h.not.mpr ua,l⟩
  · intro a b ha hb
    obtain ⟨g,ua,ub⟩ := kernelWitness a b ha hb
    apply (prescribed τ prop bs a b g ub).mono
    rintro v ⟨sv,hv,h,l⟩
    exact ⟨sv,hv,h.mpr ua,l⟩

theorem property13_iff (base : (↑(primesOverP K p) : Set _) ⊆ S) :
    property13 τ p S ↔ rankTwoConditions (p:=p) τ S := by
  classical
  refine ⟨tests τ,?_⟩
  rintro rank E hr ⟨B,bs,hu⟩ C hc
  let U := primesOverP K p ∪ B
  have sub : (↑U : Set _)⊆S := by
    intro v hv
    exact (Finset.mem_union.mp hv).elim (fun t => base t) (fun t => bs t)
  exact fieldHit τ U (rank U Finset.subset_union_left sub) E hr
    (fun w hw => hu w fun h => hw (Finset.mem_union_right _ h)) C hc
end
end MasseyProducts
#check @MasseyProducts.sameZero
#print axioms MasseyProducts.sameZero
#check @MasseyProducts.pairField
#print axioms MasseyProducts.pairField
#check @MasseyProducts.prescribed
#print axioms MasseyProducts.prescribed
#check @MasseyProducts.tests
#print axioms MasseyProducts.tests
#check @MasseyProducts.property13_iff
#print axioms MasseyProducts.property13_iff
