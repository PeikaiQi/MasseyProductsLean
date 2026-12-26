import Row17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

noncomputable section
open GroundTheory.LocalField ValuativeRel IntermediateField TauCeti
namespace PhaseSeventeen
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    {M : Type} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M]

theorem eOne (f : L →ₐ[K] M) (h : ramificationIndex K M=1) : ramificationIndex K L=1 := by
  letI : Algebra L M := f.toRingHom.toAlgebra
  haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  haveI : ValuativeExtension L M := valuativeExtension_algHom f
  haveI : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite K L M
  rw [ramificationIndex_tower K L M] at h
  exact Nat.eq_one_of_dvd_one ⟨_,h.symm⟩

abbrev inertia (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :=
  (maximalUnramifiedExtension F (SeparableClosure F)).fixingSubgroup

theorem fieldRangeCriterion [CharZero K] (f : L →ₐ[K] SeparableClosure K) :
    inertia K ≤ f.fieldRange.fixingSubgroup ↔ ramificationIndex K L=1 := by
  constructor
  · intro fix
    have sub : f.fieldRange ≤ maximalUnramifiedExtension K (SeparableClosure K) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (maximalUnramifiedExtension K (SeparableClosure K))]
      intro y hy
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have t := fix hσ
      rw [IntermediateField.mem_fixingSubgroup_iff] at t
      exact t y hy
    obtain ⟨x,hx⟩ := Field.exists_primitive_element K L
    obtain ⟨E,he,mem⟩ := mem_maximalUnramifiedExtension_iff.mp (sub (show f x ∈ f.fieldRange from ⟨x,rfl⟩))
    have e : f.fieldRange ≤ E := by
      exact by
        have u := congrArg (fun N : IntermediateField K L => N.map f) hx
        rw [adjoin_map,Set.image_singleton,← AlgHom.fieldRange_eq_map] at u
        rw [← u,adjoin_simple_le_iff]
        exact mem
    letI := he.1
    letI := (finiteExtensionStructure K E).rel
    letI := (finiteExtensionStructure K E).top
    haveI := finiteExtensionStructure_isNonarchimedeanLocalField K E
    haveI := finiteExtensionStructure_valuativeExtension K E
    exact eOne ((IntermediateField.inclusion e).comp f.equivFieldRange.toAlgHom) he.ramificationIndex_eq_one
  · intro h
    apply IntermediateField.fixingSubgroup_antitone
    apply IsUnramifiedSubextension.le_maximalUnramifiedExtension
    haveI : FiniteDimensional K f.fieldRange := f.equivFieldRange.toLinearEquiv.finiteDimensional
    refine ⟨inferInstance,?_⟩
    intro _ _ _ _
    exact eOne f.equivFieldRange.symm.toAlgHom h
end PhaseSeventeen
end
open GroundTheory.Global GroundTheory.LocalField NumberField IsDedekindDomain IntermediateField TauCeti TauCeti.RestrictedRamification MasseyResearch
open AdicLiesOver
noncomputable section
namespace PhaseSeventeen
variable {K : Type} [Field K] [NumberField K]
  (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [NumberField E]
  (v : Places K)
local notation "F" => v.adicCompletion K
local notation "C" => IsAlgClosure.equiv (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) (SeparableClosure (v.adicCompletion K))

theorem compatibleCompletion (τ : SeparableClosure K →ₐ[K] SeparableClosure F) :
    ∃ (w : HeightOneSpectrum (𝓞 E)) (_ : w.asIdeal.LiesOver v.asIdeal)
      (c : w.adicCompletion E →ₐ[F] SeparableClosure F), ∀ a : E,
        c (algebraMap E _ a) = τ a := by
  let j := ((C).symm.toAlgHom.restrictScalars K).comp (τ.domRestrict E)
  let w := GroundTheory.ProfCoh.placeOfAlgHom (v:=v) j
  refine ⟨w.val,w.property,(C).toAlgHom.comp (GroundTheory.ProfCoh.completionEmbeddingOfAlgHom (v:=v) j),?_⟩
  intro a
  exact (congrArg (fun z => (C) z) (GroundTheory.ProfCoh.completionEmbeddingOfAlgHom_algebraMap (v:=v) j a)).trans ((C).apply_symm_apply (τ a))

theorem fixedToUnramified
    (fix : ∀ (τ : SeparableClosure K →ₐ[K] SeparableClosure F)
      (g : AbsoluteGaloisGroup F), g ∈ inertia F → absoluteGaloisGroupMap τ g ∈ E.fixingSubgroup) :
    Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  intro P hp ho
  let w : HeightOneSpectrum (𝓞 E) := ⟨P,hp,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  haveI : w.asIdeal.LiesOver v.asIdeal := ho
  let f : w.adicCompletion E →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let j := (f.restrictScalars K).comp (IsScalarTower.toAlgHom K E (w.adicCompletion E))
  obtain ⟨τ,hτ⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (K:=K) E
    (E:=SeparableClosure K) (M:=SeparableClosure F) j
  have e (a : E) : τ a = f (algebraMap E _ a) := DFunLike.congr_fun hτ a
  have hf : inertia F ≤ f.fieldRange.fixingSubgroup := by
    intro g hg
    have he : g.toAlgHom.comp f = f := by
      apply GroundTheory.ProfCoh.adicCompletion_algHom_ext (v:=v) (L:=E) (w:=⟨w,ho⟩)
      intro x
      have hh := fix τ g hg
      rw [IntermediateField.mem_fixingSubgroup_iff] at hh
      change g (f (algebraMap E _ x)) = f (algebraMap E _ x)
      rw [← e,← absoluteGaloisGroupMap_commutes,hh x x.property]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro y ⟨x,rfl⟩
    exact DFunLike.congr_fun he x
  have hi := (fieldRangeCriterion f).mp hf
  rw [ramificationIndex,ramificationIdx_integer v w] at hi
  exact Algebra.isUnramifiedAt_iff_of_isDedekindDomain.mpr hi

end PhaseSeventeen
end

open GroundTheory.Global GroundTheory.LocalField NumberField IsDedekindDomain IntermediateField TauCeti TauCeti.RestrictedRamification MasseyResearch PhaseSeventeen
open AdicLiesOver
noncomputable section
namespace MasseyResearch
variable (K : Type) [Field K] [NumberField K] {B U : Set (Places K)} (h : B ⊆ U)
def newInertiaVanishes (H : Subgroup (GalS K U)) :=
  ∀ v ∈ U, v ∉ B → ∀ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (g : AbsoluteGaloisGroup (v.adicCompletion K)), g ∈ inertia (v.adicCompletion K) →
      localToGaloisGroupS K U v τ g ∈ H
theorem localToGaloisGroupS_eq_one_of_mem_inertia {v : Places K} (hv : v ∉ B)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {g : AbsoluteGaloisGroup (v.adicCompletion K)} (hg : g ∈ inertia (v.adicCompletion K)) :
    localToGaloisGroupS K B v τ g = 1 := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  refine (AlgEquiv.restrictNormal_commutes (absoluteGaloisGroupMap τ g) _ x).trans ?_
  obtain ⟨E,hf,hu,hx⟩ := (GroundTheory.ProfCoh.mem_maxUnramifiedOutside_iff B).mp x.property
  haveI : NumberField E := NumberField.of_module_finite K _
  obtain ⟨w,hw,c,hc⟩ := compatibleCompletion E v τ
  have he := Algebra.isUnramifiedAt_iff_of_isDedekindDomain.mp (hu v hv w.asIdeal inferInstance hw)
  have hh := (fieldRangeCriterion c).mpr
    ((isUnramified_iff _ _).mp (isUnramified_adicCompletion v w he)) hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hh
  apply τ.injective
  exact (absoluteGaloisGroupMap_commutes τ g x.val).trans (hh _ ⟨_,hc ⟨x.val,hx⟩⟩)


theorem relativeInertiaKernel (H : Subgroup (GalS K U)) (closed : IsClosed (H : Set (GalS K U))) :
    (transition K h).ker ≤ H ↔ newInertiaVanishes K (B:=B) H := by
  constructor
  · intro le v hv hn τ g hg
    apply le
    exact (transitionLocal K h v τ g).trans (localToGaloisGroupS_eq_one_of_mem_inertia K hn τ hg)
  · intro vanish x hx
    let r := restrictionS K (SeparableClosure K) U
    obtain ⟨y,rfl⟩ := (restrictionQuotient K U).surjective x
    let R : Subgroup (Gal(SeparableClosure K/K)) := H.comap r.toMonoidHom
    have cls : IsClosed (R : Set (Gal(SeparableClosure K/K))) := closed.preimage r.continuous
    have sub : fixedField R ≤ maxUnramifiedOutside K (SeparableClosure K) B := by
      intro a ha
      let E := adjoin K ({a} : Set (SeparableClosure K))
      haveI : FiniteDimensional K E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
      haveI : NumberField E := NumberField.of_module_finite K _
      refine (GroundTheory.ProfCoh.mem_maxUnramifiedOutside_iff B).mpr ⟨E,inferInstance,?_,mem_adjoin_simple_self K a⟩
      intro v hv
      apply fixedToUnramified
      intro τ g hg
      have le : R ≤ E.fixingSubgroup := by
        apply (IntermediateField.le_iff_le R E).mp
        exact adjoin_simple_le_iff.mpr ha
      apply le
      change localToGaloisGroupS K U v τ g ∈ H
      by_cases hn : v ∈ U
      · exact vanish v hn hv τ g hg
      · rw [localToGaloisGroupS_eq_one_of_mem_inertia K hn τ hg]
        exact H.one_mem
    have hk := (transitionSpec K h y).symm.trans hx
    change y ∈ R
    have eq : (fixedField R).fixingSubgroup = R := InfiniteGalois.fixingSubgroup_fixedField ⟨R,cls⟩
    rw [← eq]
    apply IntermediateField.fixingSubgroup_antitone sub
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    let z : maxUnramifiedOutside K (SeparableClosure K) B := ⟨a,ha⟩
    exact (AlgEquiv.restrictNormal_commutes y _ z).symm.trans
      (congrArg (fun f : GalS K B => (f z).val) hk)
end MasseyResearch
end



open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime]

noncomputable def charHom (x : scalarChars p G) : G →ₜ* Multiplicative (ZMod p) where
  toMonoidHom := MonoidHom.mk' (fun g => Multiplicative.ofAdd (x.val g)) (fun a b => x.property.2 a b)
  continuous_toFun := x.property.1

variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B ⊆ U)
theorem pullCharRange {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (q : G →ₜ* H) (quotient : Topology.IsQuotientMap q) (x : scalarChars p G) (hk : q.ker ≤ (charHom x).ker) :
    x ∈ LinearMap.range (pullChar (p:=p) q) := by
  classical
  let sur := quotient.surjective
  let s := Function.surjInv sur
  have qs : Function.RightInverse s q := Function.rightInverse_surjInv _
  have eq {a b : G} (e : q a=q b) : x.val a=x.val b := by
    change charHom x a=charHom x b;apply inv_mul_eq_one.mp
    rw [← map_inv,← map_mul];apply hk;change q (a⁻¹*b)=1;rw [map_mul,map_inv,e,inv_mul_cancel]
  let y := x.val ∘ s
  have back (g) : y (q g)=x.val g := eq (qs _)
  refine ⟨⟨y,quotient.continuous_iff.mpr (by rw [show y ∘ q=x.val from funext back];exact x.property.1),?_⟩,Subtype.ext (funext back)⟩
  intro a b
  obtain ⟨a,rfl⟩ := sur a;obtain ⟨b,rfl⟩ := sur b
  change y (q a*q b)=y (q a)+y (q b)
  rw [← map_mul,back,back,back,x.property.2]
theorem transitionQuotient : Topology.IsQuotientMap (transition K h) :=
  (transition K h).continuous.isClosedMap.isQuotientMap (transition K h).continuous (transitionOnto K h)
theorem characterDescent (x : scalarChars p (GalS K U))
    (unram : newInertiaVanishes K (B:=B) (charHom x).ker) : x ∈ LinearMap.range (pullChar (p:=p) (transition K h)) := by
  classical
  apply pullCharRange _ (transitionQuotient h)
  exact (relativeInertiaKernel K h (charHom x).ker
    (isClosed_singleton.preimage (charHom x).continuous)).mpr unram
end MasseyResearch


namespace MasseyResearch
variable (K : Type) [Field K] [NumberField K]
theorem localToGaloisGroupS_comp (S : Set (HeightOneSpectrum (𝓞 K)))
    (v : HeightOneSpectrum (𝓞 K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) (g : AbsoluteGaloisGroup K)
    (σ : AbsoluteGaloisGroup (v.adicCompletion K)) :
    localToGaloisGroupS K S v (τ.comp (g : SeparableClosure K →ₐ[K] SeparableClosure K)) σ =
      (restrictionS K (SeparableClosure K) S g)⁻¹ * localToGaloisGroupS K S v τ σ *
        restrictionS K (SeparableClosure K) S g := by
  exact (congrArg (fun x => restrictionS K (SeparableClosure K) S x)
    (GroundTheory.ProfCoh.decompHom_comp τ g σ)).trans (by
      rw [map_mul,map_mul,map_inv] <;> rfl)
end MasseyResearch

open TauCeti TauCeti.RestrictedRamification
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
theorem embeddingsDiffer {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]
    [Normal F E] (τ σ : E →ₐ[F] L) : ∃ g : E ≃ₐ[F] E, τ.comp g.toAlgHom=σ := by
  letI := τ.toAlgebra
  letI : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq (fun x => (τ.commutes x).symm)
  exact ⟨σ.restrictNormal' E,AlgHom.ext (fun x => σ.restrictNormal_commutes E x)⟩

theorem scalarLocEmbeddingIndependent (U : Set (Places K)) (v : Places K)
    (τ σ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) (x : scalarChars p (GalS K U))
    (g : AbsoluteGaloisGroup (v.adicCompletion K)) :
    charHom x (localToGaloisGroupS K U v σ g)=charHom x (localToGaloisGroupS K U v τ g) := by
  obtain ⟨a,rfl⟩ := embeddingsDiffer τ σ
  rw [localToGaloisGroupS_comp,map_mul,map_mul,map_inv,mul_comm (_⁻¹) _,mul_assoc,inv_mul_cancel,mul_one]

end MasseyResearch


open TauCeti TauCeti.RestrictedRamification
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
variable (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
variable {B U : Set (Places K)} (h : B ⊆ U)
theorem locallyZeroCharacterDescends (x : globalChars p K U) (loc : ∀ v∈U, charLoc τ U v x=0) :
    x ∈ LinearMap.range (pullChar (p:=p) (transition K h)) := by
  apply characterDescent h x
  intro v hv _ σ g _
  change charHom x (localToGaloisGroupS K U v σ g)=1
  rw [scalarLocEmbeddingIndependent U v (τ v) σ x g]
  exact congrArg (fun c : scalarChars p (AbsoluteGaloisGroup (v.adicCompletion K)) => c.val g) (loc v hv)

include h in
theorem scalarHasseAtFirstStage (A : Finset (Places K)) (sub : (A : Set (Places K)) ⊆ U)
    (q : Places K) (hq : q∈U) (a : globalChars p K B)
    (detect : detectionKernel (charLoc τ B) A=Submodule.span (ZMod p) {a})
    (visible : charLoc τ B q a≠0) (x : globalChars p K U)
    (loc : ∀ v∈U, charLoc τ U v x=0) : x=0 := by
  obtain ⟨b,hb⟩ := locallyZeroCharacterDescends τ h x loc
  have zero (v) (hv : v∈U) : charLoc τ B v b=0 :=
    (charLocInflate τ h b v).symm.trans ((congrArg (charLoc τ U v) hb).trans (loc v hv))
  have mem : b ∈ detectionKernel (charLoc τ B) A :=
    (Submodule.mem_iInf _).mpr (fun v => (Submodule.mem_iInf _).mpr (fun hv => zero v (sub hv)))
  rw [detect,Submodule.mem_span_singleton] at mem
  obtain ⟨c,hc⟩ := mem
  have killed : c • charLoc τ B q a=0 := (map_smul (charLoc τ B q) c a).symm.trans ((congrArg (charLoc τ B q) hc).trans (zero q hq))
  have z : c=0 := (smul_eq_zero.mp killed).resolve_right visible
  have bz : b=0 := hc.symm.trans (z ▸ zero_smul (ZMod p) a)
  rw [← hb,bz,map_zero]
end MasseyResearch



set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false




open TauCeti TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
variable (e : placeEmbeddings K) (B A : Finset (Places K))
theorem detectedAuxiliaryDescent
    (det : detectionKernel (charLoc (p:=p) (fun v => e (.inl v)) B) A=⊥)
    (d : globalChars p K (B∪A : Finset _))
    (away : ∀ v ∈ A, charLoc (fun v => e (.inl v)) (B∪A : Finset _) v d=0) : d=0 := by
  let U := B∪A
  let h : (B:Set (Places K)) ⊆ (U:Set (Places K)) := Finset.subset_union_left
  obtain ⟨b,hb⟩ := characterDescent h d (by
    intro v hv hn σ g _
    have hA : v∈A := (Finset.mem_union.mp hv).resolve_left hn
    change charHom d (localToGaloisGroupS K U v σ g)=1
    apply (scalarLocEmbeddingIndependent (K:=K) (p:=p) (↑U) v (e (.inl v)) σ d g).trans
    exact congrArg (fun z : newLocalChars (p:=p) v => z.val g) (away v hA))
  have mem : b∈detectionKernel (charLoc (fun v => e (.inl v)) B) A :=
    (Submodule.mem_iInf _).mpr (fun v => (Submodule.mem_iInf _).mpr (fun hv =>
      (charLocInflate (fun v => e (.inl v)) h b v).symm.trans
        ((congrArg (charLoc (fun v => e (.inl v)) U v) hb).trans (away v hv))))
  rw [det] at mem;rw [← hb,show b=0 from mem,map_zero]

theorem approximationOfOrthogonality
    [Fintype (oldPlaceIndex B)] [DecidableEq (oldPlaceIndex B)]
    (pair : (j : oldPlaceIndex B) → oldLocalChars (p:=p) B j ≃ₗ[ZMod p] Module.Dual (ZMod p) (oldLocalChars (p:=p) B j))
    (pairA : (v : ↥A) → newLocalChars (p:=p) v.val ≃ₗ[ZMod p] Module.Dual (ZMod p) (newLocalChars (p:=p) v.val))
    (orth : ∀ (b : (j : oldPlaceIndex B) → oldLocalChars (p:=p) B j) (c : (v : ↥A) → newLocalChars (p:=p) v.val),
      (∀ x : globalChars p K (B∪A : Finset _), (∑ j, pair j (b j) (oldRestriction e B A x j)) +
        ∑ v : ↥A, pairA v (c v) (charLoc (fun q => e (.inl q)) (B∪A : Finset _) v.val x)=0) →
      ∃ d : globalChars p K (B∪A : Finset _), oldRestriction e B A d=b ∧
        ∀ v : ↥A, charLoc (fun q => e (.inl q)) (B∪A : Finset _) v.val d=c v)
    (det : detectionKernel (charLoc (p:=p) (fun v => e (.inl v)) B) A=⊥) :
    Function.Surjective (oldRestriction (p:=p) e B A) := by
  let l := oldRestriction (p:=p) e B A
  by_contra no
  have hlt : l.range<⊤ := lt_top_iff_ne_top.mpr (fun eq => no (LinearMap.range_eq_top.mp eq))
  obtain ⟨f,nz,hf⟩ := l.range.exists_le_ker_of_lt_top hlt
  let b (j : oldPlaceIndex B) := (pair j).symm (f.comp (LinearMap.single (ZMod p) (fun j : oldPlaceIndex B => ↥(oldLocalChars (p:=p) B j)) j))
  have total (v : (j : oldPlaceIndex B) → oldLocalChars (p:=p) B j) : (∑ j, pair j (b j) (v j))= f v := by
    simp only [b,LinearEquiv.apply_symm_apply,LinearMap.comp_apply,← map_sum]
    apply congrArg f
    change (∑ j, Pi.single j (v j))=v
    funext k; simp [Finset.sum_apply,Pi.single_apply]
  obtain ⟨d,hd,ha⟩ := orth b 0 (fun x => by
    simp only [Pi.zero_apply,map_zero,LinearMap.zero_apply,Finset.sum_const_zero,add_zero,total]
    exact hf ⟨x,rfl⟩)
  have zero := detectedAuxiliaryDescent e B A det d (fun v hv => ha ⟨v,hv⟩)
  rw [zero,map_zero] at hd
  apply nz;apply LinearMap.ext;intro v;change f v=0
  rw [← total v,← hd];simp
end
end MasseyResearch





open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 750000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable (e : placeEmbeddings K)
theorem approximationAtDetection (B A : Finset (Places K)) (orth : finiteOrthogonality (p:=p) e B A)
    (det : detectionKernel (charLoc (p:=p) (fun v => e (.inl v)) B) A=⊥) :
    Function.Surjective (oldRestriction (p:=p) e B A) := by
  classical
  obtain ⟨P,Q,orth⟩ := orth
  exact approximationOfOrthogonality e B A P Q orth det
end
end MasseyResearch

open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
    (e : placeEmbeddings K) (B A : Finset (Places K))
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} [NeZero n] (hn : 3≤n) (xs : Fin n → globalChars p K (B∪A : Finset _))
    (D : DefiningSystem (GalS K (B∪A : Finset _)) (ZMod p) n (fun i => (xs i).val))
    (pair : ∀ j : allPlaces K, localTateCup (AbsoluteGaloisGroup (placeField K j)) p)
    (visible : ∀ v∈A, pullChar (restrictedLoc K e (↑(B∪A)) (.inl v)) (xs ⟨0,by omega⟩)≠0)
/- Lemma 9.2 for the complete family of places, including real places at two. -/
include pair visible in
theorem allPlaceCorrection (approx : Function.Surjective (oldRestriction (p:=p) e B A)) :
    ∃ t : globalChars p K (B∪A : Finset _), ∀ j : ramifiedAndInfinite (K:=K) (↑(B∪A) : Set (Places K)),
      localColumnEquation (sequenceZM D hn).inclDistribMulActionHom D hn (selectedLoc e (↑(B∪A))) j (pullChar (selectedLoc e (↑(B∪A)) j) t) := by
  classical
  let r := restrictedLoc K e (↑(B∪A))
  choose a ha using fun j : oldPlaceIndex B => prescribedCorrection xs D hn (r (actualPlace j)) (pair _)
  obtain ⟨t,eq⟩ := approx a
  have old (j : oldPlaceIndex B) : correctionWorks xs D hn (r (actualPlace j)) (pullChar (r (actualPlace j)) t) := by
    have ev : pullChar (r (actualPlace j)) t=a j := congrFun eq j
    exact ev ▸ ha j
  refine ⟨t,fun ⟨j,hj⟩ => ?_⟩;cases j with
  | inr w => exact old (.inr w)
  | inl v =>
    by_cases hb : v∈B
    · exact old (.inl ⟨v,hb⟩)
    have hv : v∈A := (Finset.mem_union.mp hj).resolve_left hb
    exact arbitraryVisibleCorrection xs D hn (r (.inl v)) (pair _) (visible v hv) _
end
end MasseyResearch


open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
def projectedCharacter (ε : M →+ ZMod p) (inv : ∀ (g : G) m, ε (g • m)=ε m)
    (c : Z1 G M) : scalarChars p G :=
  ⟨ε ∘ c.val,continuous_of_discreteTopology.comp (mem_Z1_iff.mp c.property).1,fun g t => by
    change ε (c.val (g*t))=ε (c.val g)+ε (c.val t)
    rw [(mem_Z1_iff.mp c.property).2,map_add,inv];abel⟩
end MasseyResearch

open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {B U : Set (Places K)} (h : B ⊆ U)
    (e : placeEmbeddings K) (A : Finset (Places K)) (sub : (A : Set (Places K)) ⊆ U)
    (q : Places K) (hq : q∈U) (a : globalChars p K B)
    (det : detectionKernel (charLoc (fun v => e (.inl v)) B) A=Submodule.span (ZMod p) {a})
    (vis : charLoc (fun v => e (.inl v)) B q a≠0)
set_option maxHeartbeats 1600000 in
include h sub hq det vis in
theorem arithmeticScalarShaZero {Z : Type} [AddCommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z]
    [DistribMulAction (GalS K U) Z] [ContinuousSMul (GalS K U) Z]
    (ε : Z →+ ZMod p) (inj : Function.Injective ε) (inv : ∀ (g : GalS K U) z, ε (g • z)=ε z)
    (x : arithmeticShaOne (A:=Z) U e) : x.val=0 := by
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk_surjective x.val
  let y := projectedCharacter ε inv c
  have hz := scalarHasseAtFirstStage (p:=p) (fun v => e (.inl v)) h A sub q hq a det vis y (by
    intro v hv
    have loc : localRestrictionOne (M:=Z) (restrictedLoc K e U (.inl v)) (H1pi (GalS K U) Z c)=0 := by
      rw [show H1pi _ Z c=x.val from hc];exact AddSubgroup.mem_iInf.mp x.property (⟨.inl v,hv⟩ : ramifiedAndInfinite U)
    have hp := (restrictedClassZero (restrictedLoc K e U (.inl v)) c).mp loc
    obtain ⟨z,hz⟩ := hp
    apply Subtype.ext;funext g
    change ε (c.val (restrictedLoc K e U (.inl v) g))=0
    rw [hz g,map_sub,inv,sub_self])
  rw [← hc,H1pi_eq_zero_iff,mem_B1_iff]
  refine ⟨0,fun g => ?_⟩
  rw [smul_zero,sub_zero];apply inj;rw [map_zero]
  exact (congrArg (fun z : globalChars p K U => z.val g) hz).symm
end MasseyResearch



open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {B U : Set (Places K)}
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : GalS K U →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable (h : B ⊆ U) (e : placeEmbeddings K) (A : Finset (Places K)) (sub : (A : Set (Places K)) ⊆ U)
    (q : Places K) (hq : q∈U) (a : globalChars p K B)
    (det : detectionKernel (charLoc (fun v => e (.inl v)) B) A=Submodule.span (ZMod p) {a})
    (vis : charLoc (fun v => e (.inl v)) B q a≠0)
    {M W : Type} [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K U) M] [ContinuousSMul (GalS K U) M]
    [AddCommGroup W] [Finite W] [TopologicalSpace W] [DiscreteTopology W]
    [DistribMulAction (GalS K U) W] [ContinuousSMul (GalS K U) W]
    (E : DiscreteShortExact (GalS K U) (ZMod p) M W) (s : M →+ ZMod p)
    (split : ∀ r, s (E.incl r)=r) (row : GalS K U → W →+ ZMod p)
    (action : ∀ g m, s (g • m)=s m+row g (E.proj m))

include h sub hq det vis in
theorem selectedRowOnto
    (reduce : ∀ x : H1 (GalS K U) (InternalHom (GalS K U) W (ZMod p)),
      (∀ j, ∃ n : ℕ, localRestrictionOne (selectedLoc e U j) x =
        n • localRestrictionOne (selectedLoc e U j) (H1pi _ _ (rowGammaCocycle E s split row action))) →
      ∃ n : ℕ, x-n • H1pi _ _ (rowGammaCocycle E s split row action) ∈ arithmeticShaOne U e) :
    Function.Surjective (pushShaOne (selectedLoc e U) (projectedDual (ZMod p) E)) := by
  let G := GalS K U
  let S := rowDualExact E s split
  let u := InternalHom.of G s
  apply dualShaOntoFromLocalLines S u _ (rowGammaCocycle E s split row action)
    (rowGammaCoboundary E s split row action) (selectedLoc e U) _ reduce
  · intro z
    let v := z.toAddMonoidHom 1
    refine ⟨v.val,?_⟩
    apply (InternalHom.zmodEquiv G).injective
    rw [map_nsmul]
    change v=v.val • s (E.incl 1)
    rw [split,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,smul_eq_mul,mul_one]
  · let ev : InternalHom G (ZMod p) (ZMod p) ≃+ ZMod p := InternalHom.zmodEquiv G
    exact arithmeticScalarShaZero h e A sub q hq a det vis ev.toAddMonoidHom ev.injective (fun g z =>
      InternalHom.zmodEquiv_smul (fun (_ : G) (_ : ZMod p) => rfl) g z)

end
end MasseyResearch


open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]

theorem representativeOfLocalMultiple (r : H →ₜ* G) (f c : Z1 G A) (m : ℕ)
    (e : localRestrictionOne r (H1pi G A f)=m • localRestrictionOne r (H1pi G A c)) :
    ∃ a : A, ∀ g, f.val (r g) = m • c.val (r g) + r g • a - a := by
  letI := restrictAction A r
  letI : ContinuousSMul H A := ⟨(continuous_smul (M:=G) (X:=A)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let pull (z : Z1 G A) := cocyclesMap1 G A H A r (AddMonoidHom.id A) continuous_id (fun _ _ => rfl) z
  change (pull f : H1 H A)=m • (pull c : H1 H A) at e
  rw [← QuotientAddGroup.mk_nsmul,H1pi_eq_iff,mem_B1_iff] at e
  obtain ⟨a,ha⟩ := e
  refine ⟨a,fun g => ?_⟩
  have h := ha g
  change r g • a-a = f.val (r g)-m • c.val (r g) at h
  calc
    _ = (r g • a-a) + m • c.val (r g) := sub_eq_iff_eq_add.mp h.symm
    _ = _ := by abel

theorem spanSingletonAsMultiples {V : Type*} [AddCommGroup V] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] {x c : V} : x ∈ Submodule.span (ZMod p) {c} ↔ ∃ m : ℕ, x=m • c := by
  rw [Submodule.mem_span_singleton];constructor
  · rintro ⟨s,rfl⟩;exact ⟨s.val,by rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]⟩
  · rintro ⟨m,rfl⟩;exact ⟨m,Nat.cast_smul_eq_nsmul (ZMod p) m c⟩

end MasseyResearch



open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B ⊆ U)
  {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction (GalS K B) A] [DistribMulAction (GalS K U) A]
  [ContinuousSMul (GalS K B) A] [ContinuousSMul (GalS K U) A]
  (act : ∀ (g : GalS K U) (a : A), transition K h g • a=g • a)
theorem map_one_of_mem_Z1 {G : Type} [Group G] [TopologicalSpace G] [DistribMulAction G A]
    {f : G → A} (hf : f ∈ Z1 G A) : f 1 = 0 := by
  have h := (mem_Z1_iff.mp hf).2 1 1
  rw [one_mul,one_smul] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))
theorem conjugateInertiaZero {G : Type} [Group G] [TopologicalSpace G] [DistribMulAction G A]
    [ContinuousSMul G A] (c : Z1 G A) (r u : G) (hz : c.val u=0)
    (triv : ∀ a : A, u • a=a) : c.val (r⁻¹*u*r)=0 := by
  have law := (mem_Z1_iff.mp c.property).2
  rw [mul_assoc,law,law,triv,hz,add_zero]
  have e := law r⁻¹ r
  rw [inv_mul_cancel,map_one_of_mem_Z1 c.property] at e
  exact e.symm
end MasseyResearch

open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology Matrix
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 2200000
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B⊆U)
    (e : placeEmbeddings K) {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : GalS K U →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (D : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
    (f : Z1 (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)))
    (old : ∀ g ∈ (transition K h).ker, ∀ v : BlockSpace D (prefixM n hn), g • v=v)
    (loc : explicitCoeff1 _ _ (InternalHom.precomp (GalS K U) (sequenceZM D hn).projDistribMulActionHom)
      continuous_of_discreteTopology (H1pi _ _ f) ∈ arithmeticShaOne U e)
include old loc in
theorem prefixInertiaDescent : ∀ g ∈ (transition K h).ker, f.val g=0 := by
  let π := (prefixDual (p:=p) (sequenceZM D hn)).inclDistribMulActionHom
  let z := cocyclesMap1 (GalS K U) _ (GalS K U) _ (ContinuousMonoidHom.id _)
    π.toAddMonoidHom continuous_of_discreteTopology (fun g x => π.map_smul g x) f
  let H : Subgroup (GalS K U) := {
    carrier := {g | f.val g=0}
    one_mem' := map_one_of_mem_Z1 f.property
    mul_mem' := fun {a b} ha hb => by change f.val (a*b)=0;rw [(mem_Z1_iff.mp f.property).2,show f.val a=0 from ha,show f.val b=0 from hb,smul_zero,zero_add]
    inv_mem' := fun {a} ha => by
      have law := (mem_Z1_iff.mp f.property).2 a⁻¹ a
      rw [inv_mul_cancel,map_one_of_mem_Z1 f.property,show f.val a=0 from ha,smul_zero,zero_add] at law;exact law.symm }
  change (transition K h).ker ≤ H
  apply (relativeInertiaKernel K h H (isClosed_singleton.preimage (mem_Z1_iff.mp f.property).1)).mpr
  intro v hv hnB σ g hg
  let u := localToGaloisGroupS K U v (e (.inl v)) g
  have hk : u∈(transition K h).ker := (transitionLocal K h v _ g).trans (localToGaloisGroupS_eq_one_of_mem_inertia K hnB _ hg)
  have principal := (restrictedClassZero (restrictedLoc K e U (.inl v)) z).mp
    (AddSubgroup.mem_iInf.mp loc (⟨.inl v,hv⟩ : ramifiedAndInfinite U))
  obtain ⟨a,ha⟩ := principal
  have eq : π (f.val u)=u • a-a := ha g
  have dualfix (t : GalS K U) (ht : t∈(transition K h).ker) (x : InternalHom (GalS K U) (BlockSpace D (prefixM n hn)) (ZMod p)) :
      t • x=x := by
    apply InternalHom.ext;apply AddMonoidHom.ext;intro m
    change x.toAddMonoidHom (t⁻¹ • m)=x.toAddMonoidHom m
    rw [old t⁻¹ ((transition K h).ker.inv_mem ht)]
  have zero : f.val u=0 := (prefixDual (p:=p) (sequenceZM D hn)).incl_injective (by
    change π (f.val u)=π 0;rw [eq,dualfix u hk,sub_self,map_zero])
  obtain ⟨r,hr⟩ := embeddingsDiffer (e (.inl v)) σ
  change f.val (localToGaloisGroupS K U v σ g)=0
  rw [← hr]
  refine (congrArg f.val (localToGaloisGroupS_comp K U v (e (.inl v)) r g)).trans ?_
  apply conjugateInertiaZero f _ u zero
  intro a
  apply (prefixDual (p:=p) (sequenceZM D hn)).incl_injective
  exact (π.map_smul u a).trans (dualfix u hk (π a))
variable (E : DefiningSystem (GalS K U) (ZMod p) n χ) (F : Z1 (GalS K U) (InternalHom (GalS K U) (rowSpace D) (ZMod p))) (c : ZMod p)
    (he : E.entry=modifiedEntry D F c)
    (proj : ∀ g, (F.val g).toAddMonoidHom.comp (sequenceWQ D hn).incl=(f.val g).toAddMonoidHom)
include he proj in
theorem samePrefixOnKernel (zero : ∀ g ∈ (transition K h).ker, f.val g=0) (g : GalS K U) (hg : g∈(transition K h).ker) :
    blockMatrix E (prefixM n hn) g=blockMatrix D (prefixM n hn) g := by
  ext i j
  by_cases h0 : i.val=0 ∧ j.val∈(quotientN n).indices
  · have jw : j.val∈(quotientM n hn).indices := Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp h0.2).1,Finset.mem_Iio.mp j.property⟩
    have z := correctionOnW D hn f F proj g ⟨j.val,jw⟩
    rw [zero g hg] at z
    change twistedRow D F g j.val=0 at z
    simp [blockMatrix,he,modifiedEntry,h0,z]
  · simp [blockMatrix,he,modifiedEntry,h0]
end
end MasseyResearch
#check @PhaseSeventeen.eOne
#print axioms PhaseSeventeen.eOne
#check @PhaseSeventeen.fieldRangeCriterion
#print axioms PhaseSeventeen.fieldRangeCriterion
#check @PhaseSeventeen.compatibleCompletion
#print axioms PhaseSeventeen.compatibleCompletion
#check @PhaseSeventeen.fixedToUnramified
#print axioms PhaseSeventeen.fixedToUnramified
#check @MasseyResearch.localToGaloisGroupS_eq_one_of_mem_inertia
#print axioms MasseyResearch.localToGaloisGroupS_eq_one_of_mem_inertia
#check @MasseyResearch.relativeInertiaKernel
#print axioms MasseyResearch.relativeInertiaKernel
#check @MasseyResearch.characterDescent
#print axioms MasseyResearch.characterDescent
#check @MasseyResearch.localToGaloisGroupS_comp
#print axioms MasseyResearch.localToGaloisGroupS_comp
#check @MasseyResearch.scalarLocEmbeddingIndependent
#print axioms MasseyResearch.scalarLocEmbeddingIndependent
#check @MasseyResearch.scalarHasseAtFirstStage
#print axioms MasseyResearch.scalarHasseAtFirstStage
#check @MasseyResearch.approximationAtDetection
#print axioms MasseyResearch.approximationAtDetection
#check @MasseyResearch.allPlaceCorrection
#print axioms MasseyResearch.allPlaceCorrection
#check @MasseyResearch.arithmeticScalarShaZero
#print axioms MasseyResearch.arithmeticScalarShaZero
#check @MasseyResearch.selectedRowOnto
#print axioms MasseyResearch.selectedRowOnto
#check @MasseyResearch.prefixInertiaDescent
#print axioms MasseyResearch.prefixInertiaDescent
#check @MasseyResearch.samePrefixOnKernel
#print axioms MasseyResearch.samePrefixOnKernel

/- THIRD-PARTY NOTICE • MODIFIED SOURCE
This module includes material adapted for the historical Lean environment.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Licensed under Apache 2.0. See NOTICE, LICENSES/TauCeti-Apache-2.0.txt
and provenance.json for the affected source paths and changes.
-/
