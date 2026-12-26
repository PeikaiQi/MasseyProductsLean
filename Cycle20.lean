import Stage20
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 80000
variable {G H L A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [DistribMulAction H A] [ContinuousSMul H A]
    (q : H →ₜ* G) (act : ∀ (g : H) (a : A),q g • a=g • a)
abbrev pullTwo := explicitMap2 G A H A q (AddMonoidHom.id A) continuous_id act
theorem primitiveTest (z : Z2 G A) (r : L →ₜ* G) :
    localRestrictionTwo r (H2pi G A z)=0 ↔ placePrimitive r (fun t => z.val (r t.1,r t.2)) := by
  letI := restrictAction A r
  letI : ContinuousSMul L A := ⟨(continuous_smul (M:=G) (X:=A)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  change explicitMap2 G A L A r (AddMonoidHom.id A) continuous_id (fun _ _ => rfl) (z : H2 G A)=0 ↔ _
  rw [explicitMap2_mk,H2pi_eq_zero_iff,mem_B2_iff']
  rfl
theorem pullLocal (r : L →ₜ* H) (s : L →ₜ* G) (e : ∀ g,q (r g)=s g) (x : H2 G A) :
    localRestrictionTwo r (pullTwo q act x)=0 ↔ localRestrictionTwo s x=0 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  let w := cocyclesMap2 G A H A q (AddMonoidHom.id A) continuous_id act z
  change localRestrictionTwo r (H2pi H A w)=0 ↔ localRestrictionTwo s (H2pi G A z)=0
  rw [primitiveTest,primitiveTest]
  apply exists_congr;intro f;apply and_congr_right;intro _
  apply forall_congr';intro g;apply forall_congr';intro h
  change (r g • f h-f (g*h)+f g=z.val (q (r g),q (r h))) ↔ s g • f h-f (g*h)+f g=z.val (s g,s h)
  rw [← e,← e,act]
include act in
theorem descendCycle (sur : Function.Surjective q) (z : Z2 H A) (f : G × G → A) (cf : Continuous f)
    (eq : ∀ g h,f (q g,q h)=z.val (g,h)) :
    ∃ w : Z2 G A, w.val=f ∧ pullTwo q act (H2pi G A w)=H2pi H A z := by
  have closed : d2 G A f=0 := by
    funext ⟨g,h,k⟩
    obtain ⟨x,rfl⟩ := sur g
    obtain ⟨y,rfl⟩ := sur h
    obtain ⟨t,rfl⟩ := sur k
    rw [d2_apply,← map_mul,← map_mul,eq,eq,eq,eq,act]
    exact congrFun (show d2 H A z.val=0 from z.property.2) (x,y,t)
  let w : Z2 G A := ⟨f,mem_C2_iff.mpr cf,closed⟩
  exact ⟨w,rfl,congrArg (H2pi H A) (show cocyclesMap2 G A H A q (AddMonoidHom.id A) continuous_id act w=z from
    Subtype.ext (funext fun ⟨g,h⟩ => eq g h))⟩
variable {K : Type} [Field K] [NumberField K] (e : placeEmbeddings K)
    (B : Set (Places K)) [Finite A] [DistribMulAction (GalS K B) A] [ContinuousSMul (GalS K B) A]
theorem stageAbsoluteSha [DistribMulAction (AbsoluteGaloisGroup K) A] [ContinuousSMul (AbsoluteGaloisGroup K) A]
    (a : ∀ g : AbsoluteGaloisGroup K, ∀ m : A, restrictionS K (SeparableClosure K) B g • m=g • m) (x : H2 (GalS K B) A) :
    pullTwo (restrictionS K (SeparableClosure K) B) a x ∈ shaTwo (absoluteLoc K e) A → x ∈ shaTwo (selectedLoc e B) A := by
  intro h
  exact AddSubgroup.mem_iInf.mpr fun j =>
    (pullLocal _ a _ _ (fun _ => rfl) x).mp (AddSubgroup.mem_iInf.mp h j.val)
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K] [NumberField K] (e : placeEmbeddings K)
    (P : Finset (Places K)) (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (AbsoluteGaloisGroup K) A] [ContinuousSMul (AbsoluteGaloisGroup K) A]
abbrev shaCycles := (shaTwo (absoluteLoc K e) A).comap (H2pi _ A)
def stagedCycles (U : Finset (Places K)) : AddSubgroup (shaCycles e A) where
  carrier := {x | ∃ f : GalS K U × GalS K U → A,Continuous f ∧
    ∀ g h,f (stageProj U g,stageProj U h)=x.val.val (g,h)}
  zero_mem' := ⟨0,continuous_const,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨f,cf,hf⟩ ⟨g,cg,hg⟩
    refine ⟨f+g,cf.add cg,fun a b => ?_⟩
    exact congrArg₂ (·+·) (hf a b) (hg a b)
  neg_mem' := by
    rintro x ⟨f,cf,hf⟩
    exact ⟨-f,cf.neg,fun a b => congrArg Neg.neg (hf a b)⟩
theorem eventuallyStaged (x : shaCycles e A) : ∃ U : Finset (Places K),P⊆U ∧ x ∈ stagedCycles e A U :=
  descendTwoCochain P x.val.val (mem_Z2_iff.mp x.val.property).1
def shaProjection : shaCycles e A →+ shaTwo (absoluteLoc K e) A :=
  ((H2pi _ A).comp (shaCycles e A).subtype).codRestrict _ (fun x => x.property)
theorem projectsOnto : Function.Surjective (shaProjection e A) := by
  rintro ⟨x,hx⟩
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨⟨z,hx⟩,rfl⟩
end
end MasseyResearch
#check @MasseyResearch.primitiveTest
#print axioms MasseyResearch.primitiveTest
#check @MasseyResearch.pullLocal
#print axioms MasseyResearch.pullLocal
#check @MasseyResearch.descendCycle
#print axioms MasseyResearch.descendCycle
#check @MasseyResearch.stageAbsoluteSha
#print axioms MasseyResearch.stageAbsoluteSha
#check @MasseyResearch.eventuallyStaged
#print axioms MasseyResearch.eventuallyStaged
#check @MasseyResearch.projectsOnto
#print axioms MasseyResearch.projectsOnto
