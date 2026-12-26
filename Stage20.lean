import Copy19
set_option linter.all false
open NumberField GroundTheory.Global IsDedekindDomain
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [NumberField K]
abbrev finiteProj (E : fieldStage K) := finiteGaloisProjection K E.toIntermediateField
theorem equalOnFinite (E : fieldStage K) (g h : AbsoluteGaloisGroup K) :
    finiteProj E g=finiteProj E h ↔ g⁻¹*h ∈ E.toIntermediateField.fixingSubgroup := by
  rw [← E.toIntermediateField.restrictNormalHom_ker]
  change _ ↔ finiteProj E (g⁻¹*h)=1
  rw [map_mul,map_inv,inv_mul_eq_one]
theorem separatedFinite (g h : AbsoluteGaloisGroup K) (eq : ∀ E : fieldStage K,finiteProj E g=finiteProj E h) : g=h := by
  apply inv_mul_eq_one.mp
  apply AlgEquiv.ext
  intro x
  let E := FiniteGaloisIntermediateField.adjoin K ({x} : Set (SeparableClosure K))
  have hx : x ∈ E.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K _ (Set.mem_singleton x)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp ((equalOnFinite E g h).mp (eq E)) x hx
variable {A X I : Type} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace X] [CompactSpace X]
theorem finiteCoordinates (c : I → X → AbsoluteGaloisGroup K) (cc : ∀ i,Continuous (c i))
    (sep : ∀ x y, (∀ i,c i x=c i y) → x=y) (f : X → A) (cf : Continuous f) :
    ∃ E : fieldStage K,∀ x y, (∀ i,finiteProj E (c i x)=finiteProj E (c i y)) → f x=f y := by
  classical
  let U (E : fieldStage K) : Set (X × X) := {z | ¬ ∀ i, finiteProj E (c i z.1)=finiteProj E (c i z.2)}
  have op (E : fieldStage K) : IsOpen (U E) := by
    let F (x : X) := fun i => finiteProj E (c i x)
    have hF : Continuous F := continuous_pi fun i => (finiteProj E).continuous.comp (cc i)
    convert (isClosed_eq (hF.comp continuous_fst) (hF.comp continuous_snd)).isOpen_compl using 1
    ext z;exact not_congr funext_iff.symm
  have mono : Monotone U := by
    intro E F h z hz he
    apply hz;intro i
    exact (equalOnFinite E _ _).mpr (E.toIntermediateField.fixingSubgroup_le (show E.toIntermediateField ≤ F.toIntermediateField from h) ((equalOnFinite F _ _).mp (he i)))
  let bad : Set (X × X) := {z | f z.1 ≠ f z.2}
  have cl : IsClosed bad := (isClosed_discrete {z : A × A | z.1≠z.2}).preimage
    ((cf.comp continuous_fst).prodMk (cf.comp continuous_snd))
  have cover : bad ⊆ ⋃ E,U E := by
    intro z hz
    by_contra h
    apply hz
    apply congrArg f
    apply sep
    intro i
    apply separatedFinite
    intro E
    exact (not_not.mp (show ¬z∈U E from fun he => h (Set.mem_iUnion.mpr ⟨E,he⟩))) i
  obtain ⟨E,hE⟩ := cl.isCompact.elim_directed_cover U op cover mono.directed_le
  exact ⟨E,fun x y he => Classical.byContradiction fun hn => hE (show (x,y) ∈ bad from hn) he⟩
theorem finiteSupport (P : Finset (Places K)) (E : fieldStage K) :
    ∃ B : Finset (Places K), P ⊆ B ∧
      GroundTheory.ProfCoh.IsUnramifiedOutside (↑B) E.toIntermediateField := by
  classical
  letI : NumberField E := NumberField.of_module_finite K E
  let f := finite_setOf_exists_ramificationIdx_ne_one K E
  refine ⟨P ∪ f.toFinset, Finset.subset_union_left, ?_⟩
  intro v hv Q hQ hOver
  apply Algebra.isUnramifiedAt_iff_of_isDedekindDomain.mpr
  by_contra ne
  let w : HeightOneSpectrum (𝓞 E) := ⟨Q,hQ,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  exact hv (Finset.mem_union_right _ (f.mem_toFinset.mpr ⟨w,hOver,ne⟩))

theorem stageCoordinates (c : I → X → AbsoluteGaloisGroup K) (cc : ∀ i,Continuous (c i))
    (sep : ∀ x y, (∀ i,c i x=c i y) → x=y) (f : X → A) (cf : Continuous f) (P : Finset (Places K)) :
    ∃ B : Finset (Places K), P⊆B ∧ ∀ x y, (∀ i,restrictionS K (SeparableClosure K) B (c i x)=
      restrictionS K (SeparableClosure K) B (c i y)) → f x=f y := by
  classical
  obtain ⟨E,hE⟩ := finiteCoordinates c cc sep f cf
  letI : NumberField E := NumberField.of_module_finite K E
  obtain ⟨B,inc,unr⟩ := finiteSupport P E
  have le : E.toIntermediateField ≤ maxUnramifiedOutside K (SeparableClosure K) (↑B) := by
    intro x hx
    exact (GroundTheory.ProfCoh.mem_maxUnramifiedOutside_iff (↑B : Set (Places K))).mpr
      ⟨E.toIntermediateField,inferInstance,unr,hx⟩
  refine ⟨B,inc,fun x y he => hE x y (fun i => (equalOnFinite E _ _).mpr ?_)⟩
  apply E.toIntermediateField.fixingSubgroup_le le
  rw [← IntermediateField.restrictNormalHom_ker]
  change restrictionS K (SeparableClosure K) B ((c i x)⁻¹*c i y)=1
  rw [map_mul,map_inv,he,inv_mul_cancel]
theorem continuousDescent {Y : Type} [TopologicalSpace Y] [T2Space Y] {q : X → Y}
    (cq : Continuous q) (sq : Function.Surjective q) {f : X → A} (cf : Continuous f)
    (hf : ∀ x y,q x=q y → f x=f y) : ∃ g : Y → A,Continuous g ∧ ∀ x,g (q x)=f x := by
  let g := f ∘ Function.surjInv sq
  have h : g ∘ q=f := funext fun x => hf _ _ (Function.rightInverse_surjInv sq (q x))
  exact ⟨g,(cq.isClosedMap.isQuotientMap cq sq).continuous_iff.mpr (by rw [h];exact cf),congrFun h⟩

theorem descendPrimitive (P : Finset (Places K)) (f : AbsoluteGaloisGroup K → A) (cf : Continuous f) :
    ∃ B : Finset (Places K), P⊆B ∧ ∃ g : GalS K B → A,Continuous g ∧ ∀ x,g (stageProj B x)=f x := by
  obtain ⟨B,hB,h⟩ := stageCoordinates (fun _ : Unit => id) (K:=K) (fun _ => continuous_id)
    (fun _ _ he => he ()) f cf P
  exact ⟨B,hB,continuousDescent (stageProj B).continuous (restrictionQuotient K _).surjective cf
    (fun x y he => h x y fun _ => he)⟩
theorem descendTwoCochain (P : Finset (Places K)) (f : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → A)
    (cf : Continuous f) :
    ∃ B : Finset (Places K), P⊆B ∧ ∃ g : GalS K B × GalS K B → A,
      Continuous g ∧ ∀ x y,g (stageProj B x,stageProj B y)=f (x,y) := by
  let c : Bool → AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → AbsoluteGaloisGroup K
    | true => Prod.fst
    | false => Prod.snd
  obtain ⟨B,hB,h⟩ := stageCoordinates c (by rintro (_|_);exact continuous_snd;exact continuous_fst)
    (fun _ _ he => Prod.ext (he true) (he false)) f cf P
  have sur : Function.Surjective (stageProj B) := (restrictionQuotient K _).surjective
  obtain ⟨g,cg,hg⟩ := continuousDescent ((stageProj B).continuous.prodMap (stageProj B).continuous)
    (sur.prodMap sur) cf (by
      intro x y he
      apply h
      rintro (_|_)
      · exact congrArg Prod.snd he
      · exact congrArg Prod.fst he)
  exact ⟨B,hB,g,cg,fun x y => hg (x,y)⟩
theorem stageSquare {B U : Finset (Places K)} (h : B⊆U) (g : AbsoluteGaloisGroup K) :
    transition K (show (B:Set _)⊆U from h) (stageProj U g)=stageProj B g :=
  transitionSpec K _ g
end
end MasseyResearch


open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K] [NumberField K] (A : Type) [AddCommGroup A] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction (AbsoluteGaloisGroup K) A]
    [ContinuousSMul (AbsoluteGaloisGroup K) A]
theorem actionStage (P : Finset (Places K)) :
    ∃ B : Finset (Places K),P⊆B ∧ ∀ U : Finset (Places K), B⊆U →
      ∃ inst : DistribMulAction (GalS K U) A, letI := inst; ContinuousSMul (GalS K U) A ∧
        ∀ g : AbsoluteGaloisGroup K,∀ a : A,stageProj U g • a=g • a := by
  let f (g : AbsoluteGaloisGroup K) (a : A) := g • a
  have cf : Continuous f := continuous_pi fun _ => continuous_id.smul continuous_const
  obtain ⟨B,hB,t,ct,ht⟩ := descendPrimitive P f cf
  refine ⟨B,hB,fun U h => ?_⟩
  let r := transition K (show (B:Set _)⊆U from h)
  let ρ (u : GalS K U) := t (r u)
  have back (g : AbsoluteGaloisGroup K) (a : A) : ρ (stageProj U g) a=g • a := by
    unfold ρ
    rw [show r (stageProj U g)=stageProj B g from stageSquare h g,ht]
  have sur : Function.Surjective (stageProj U) := (restrictionQuotient K _).surjective
  letI act : DistribMulAction (GalS K U) A := {
    smul := ρ
    one_smul := by
      intro a
      change ρ 1 a=a
      rw [← map_one (stageProj U),back,one_smul]
    mul_smul := by
      intro u v a
      obtain ⟨x,rfl⟩ := sur u
      obtain ⟨y,rfl⟩ := sur v
      change ρ (stageProj U x * stageProj U y) a=ρ (stageProj U x) (ρ (stageProj U y) a)
      rw [← map_mul,back,back,back,mul_smul]
    smul_zero := by
      intro u
      obtain ⟨g,rfl⟩ := sur u
      exact (back g 0).trans (smul_zero g)
    smul_add := by
      intro u a b
      obtain ⟨g,rfl⟩ := sur u
      change ρ (stageProj U g) (a+b)=ρ (stageProj U g) a+ρ (stageProj U g) b
      rw [back,back,back,smul_add] }
  refine ⟨act,⟨?_⟩,back⟩
  have ev : Continuous (fun x : (A → A) × A => x.1 x.2) := continuous_of_discreteTopology
  exact ev.comp (((ct.comp r.continuous).comp continuous_fst).prodMk continuous_snd)
end
end MasseyResearch




#check @MasseyResearch.finiteSupport
#print axioms MasseyResearch.finiteSupport
#check @MasseyResearch.stageCoordinates
#print axioms MasseyResearch.stageCoordinates
#check @MasseyResearch.descendPrimitive
#print axioms MasseyResearch.descendPrimitive
#check @MasseyResearch.descendTwoCochain
#print axioms MasseyResearch.descendTwoCochain
#check @MasseyResearch.stageSquare
#print axioms MasseyResearch.stageSquare
#check @MasseyResearch.actionStage
#print axioms MasseyResearch.actionStage
