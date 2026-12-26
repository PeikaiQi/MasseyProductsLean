import Inertia20
set_option linter.all false
open PhaseSeventeen
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)] (e : placeEmbeddings K)
theorem univRestrictionInverse :
    ∃ i : GalS K Set.univ →ₜ* AbsoluteGaloisGroup K,∀ g,i (restrictionS K (SeparableClosure K) Set.univ g)=g := by
  let r := restrictionS K (SeparableClosure K) Set.univ
  have sub : r.ker ≤ ⊥ := absoluteDescent Set.univ ⊥
    (show IsClosed ({1} : Set (AbsoluteGaloisGroup K)) from isClosed_singleton)
    (fun v hv => False.elim (hv trivial))
  have inj : Function.Injective r := (injective_iff_map_eq_one _).mpr (fun _ hg => sub hg)
  let u := MulEquiv.ofBijective r.toMonoidHom ⟨inj,(restrictionQuotient K Set.univ).surjective⟩
  refine ⟨⟨u.symm.toMonoidHom,?_⟩,u.symm_apply_apply⟩
  apply (restrictionQuotient K Set.univ).continuous_iff.mpr
  exact continuous_id.congr fun g => (u.symm_apply_apply g).symm
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 65000
variable {K : Type} [Field K] [NumberField K] (e : placeEmbeddings K)
    (B : Finset (Places K)) (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (GalS K B) A] [ContinuousSMul (GalS K B) A]
def testsAt (U : Set (Places K)) : AddSubgroup (H1 (GalS K B) A) :=
  shaOne (fun j : ramifiedAndInfinite U => restrictedLoc K e B j.val) A
abbrev everyTest := shaOne (restrictedLoc K e B) A
theorem testsAntitone {U V : Set (Places K)} (h : U ⊆ V) : testsAt e B A V ≤ testsAt e B A U := by
  intro x hx
  apply AddSubgroup.mem_iInf.mpr
  intro j
  have hj : j.val ∈ ramifiedAndInfinite V := by
    obtain ⟨j,hj⟩ := j
    cases j with
    | inl v => exact h hj
    | inr w => trivial
  exact AddSubgroup.mem_iInf.mp hx ⟨j.val,hj⟩
theorem testsInflate {U : Set (Places K)} (h : (B:Set _)⊆U)
    [DistribMulAction (GalS K U) A] [ContinuousSMul (GalS K U) A]
    (act : ∀ g : GalS K U, ∀ a : A, transition K h g • a=g • a)
    (x : H1 (GalS K B) A) : ramInflation h A act x ∈ arithmeticShaOne U e ↔ x ∈ testsAt e B A U := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective x
  have eq (j : ramifiedAndInfinite U) :
      localRestrictionOne (restrictedLoc K e U j.val) (ramInflation h A act (f : H1 (GalS K B) A))=0 ↔
      localRestrictionOne (restrictedLoc K e B j.val) (H1pi _ A f)=0 := by
    rw [ramInflation,explicitMap1_mk,restrictedClassZero]
    let z := cocyclesMap1 (GalS K B) A (GalS K U) A (transition K h) (AddMonoidHom.id A) continuous_id act f
    change localRestrictionOne (restrictedLoc K e U j.val) (H1pi _ A z)=0 ↔ _
    rw [restrictedClassZero]
    apply exists_congr;intro a;apply forall_congr';intro g
    have hq : transition K h (restrictedLoc K e U j.val g)=restrictedLoc K e B j.val g :=
      transitionSpec K h (absoluteLoc K e j.val g)
    change (f.val (transition K h (restrictedLoc K e U j.val g)) = restrictedLoc K e U j.val g • a-a) ↔ _
    rw [← hq,act]
  exact ⟨fun hx => AddSubgroup.mem_iInf.mpr fun j => (eq j).mp (AddSubgroup.mem_iInf.mp hx j),
    fun hx => AddSubgroup.mem_iInf.mpr fun j => (eq j).mpr (AddSubgroup.mem_iInf.mp hx j)⟩
theorem finiteWitness [Finite (H1 (GalS K B) A)] : ∃ C : Finset (Places K),B⊆C ∧
    ∀ U : Set (Places K),(C:Set _)⊆U → testsAt e B A U=everyTest e B A := by
  classical

  let Bad := {x : H1 (GalS K B) A // x ∉ everyTest e B A}
  have wit (x : Bad) : ∃ v : allPlaces K, localRestrictionOne (restrictedLoc K e B v) x.val≠0 := by
    by_contra! h
    exact x.property (AddSubgroup.mem_iInf.mpr h)
  choose v hv using wit
  let R : Set (Places K) := {w | Sum.inl w ∈ Set.range v}
  have fin : R.Finite := (Set.finite_range v).preimage Sum.inl_injective.injOn
  refine ⟨B ∪ fin.toFinset,Finset.subset_union_left,fun U h => le_antisymm ?_ ?_⟩
  · intro x hx
    by_contra no
    let z : Bad := ⟨x,no⟩
    have hz : v z ∈ ramifiedAndInfinite U := by
      cases eq : v z with
      | inl w => exact h (Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨z,eq⟩))
      | inr w => trivial
    exact hv z (AddSubgroup.mem_iInf.mp hx ⟨v z,hz⟩)
  · exact fun _ hx => AddSubgroup.mem_iInf.mpr fun j => AddSubgroup.mem_iInf.mp hx j.val
end
end MasseyResearch


open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000
variable {K : Type} [Field K] [NumberField K] (e : placeEmbeddings K)
    (B : Finset (Places K)) (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (GalS K B) A] [ContinuousSMul (GalS K B) A]
    [DistribMulAction (AbsoluteGaloisGroup K) A] [ContinuousSMul (AbsoluteGaloisGroup K) A]
    (a : ∀ g : AbsoluteGaloisGroup K,∀ x : A,stageProj B g • x=g • x)
abbrev absOne := explicitMap1 (GalS K B) A (AbsoluteGaloisGroup K) A (stageProj B) (AddMonoidHom.id A) continuous_id a
theorem absOneSha (x : H1 (GalS K B) A) :
    absOne B A a x ∈ shaOne (absoluteLoc K e) A ↔ x ∈ everyTest e B A := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective x
  let z := cocyclesMap1 (GalS K B) A (AbsoluteGaloisGroup K) A (stageProj B) (AddMonoidHom.id A) continuous_id a f
  have eq (j : allPlaces K) :
      localRestrictionOne (absoluteLoc K e j) (H1pi _ A z)=0 ↔ localRestrictionOne (restrictedLoc K e B j) (H1pi _ A f)=0 := by
    rw [restrictedClassZero,restrictedClassZero]
    apply exists_congr; intro b; apply forall_congr'; intro g
    change (f.val (stageProj B (absoluteLoc K e j g))=absoluteLoc K e j g • b-b) ↔
       f.val (stageProj B (absoluteLoc K e j g))=stageProj B (absoluteLoc K e j g) • b-b
    rw [a]
  exact ⟨fun hx => AddSubgroup.mem_iInf.mpr fun j => (eq j).mp (AddSubgroup.mem_iInf.mp hx j),
    fun hx => AddSubgroup.mem_iInf.mpr fun j => (eq j).mpr (AddSubgroup.mem_iInf.mp hx j)⟩
theorem absOneInj : Function.Injective (absOne B A a) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective x
  change absOne B A a (f : H1 (GalS K B) A)=0 at hx
  rw [absOne,explicitMap1_mk,H1pi_eq_zero_iff,mem_B1_iff] at hx
  obtain ⟨m,hm⟩ := hx
  change (f : H1 (GalS K B) A)=0
  refine H1pi_eq_zero_iff.mpr (mem_B1_iff.mpr ⟨m,fun g => ?_⟩)
  obtain ⟨t,rfl⟩ := (restrictionQuotient K (↑B)).surjective g
  exact (congrArg (fun x => x-m) (a t m)).trans (hm t)
theorem absOneOnto (x : shaOne (absoluteLoc K e) A) :
    ∃ y : everyTest e B A,absOne B A a y.val=x.val := by
  classical
  let U : Set (Places K) := Set.univ
  have h : (B:Set _)⊆U := Set.subset_univ _
  let q := transition K h
  let r := restrictionS K (SeparableClosure K) U
  letI := restrictAction A q
  letI : ContinuousSMul (GalS K U) A := ⟨(continuous_smul (M:=GalS K B) (X:=A)).comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have sq (g : AbsoluteGaloisGroup K) : q (r g)=stageProj B g :=
    transitionSpec K h g
  obtain ⟨i,hi⟩ := univRestrictionInverse (K:=K)
  have act (g : GalS K U) (m : A) : i g • m=g • m := by
    obtain ⟨g,rfl⟩ := (restrictionQuotient K U).surjective g
    change i (r g) • m=q (r g) • m
    rw [sq,a,show i (r g)=g from hi g]
  obtain ⟨f,hf⟩ := QuotientAddGroup.mk_surjective x.val
  let w := cocyclesMap1 _ A _ A i (AddMonoidHom.id A) continuous_id act f
  have hw : H1pi _ A w ∈ arithmeticShaOne U e := by
    apply AddSubgroup.mem_iInf.mpr;intro j
    apply (restrictedClassZero _ w).mpr
    have hz : localRestrictionOne (absoluteLoc K e j.val) (H1pi _ A f)=0 := by
      rw [show H1pi _ A f=x.val from hf]
      exact AddSubgroup.mem_iInf.mp x.property j.val
    obtain ⟨b,hb⟩ := (restrictedClassZero _ f).mp hz
    refine ⟨b,fun g => ?_⟩
    change f.val (i (r (absoluteLoc K e j.val g)))=r (absoluteLoc K e j.val g) • b-b
    rw [← act,show i (r (absoluteLoc K e j.val g))=_ from hi _,hb]
  obtain ⟨y,hy,-⟩ := descendArithmeticSha h (A:=A) (fun _ _ => rfl) e
    (⟨_,hw⟩ : arithmeticShaOne (A:=A) U e)
  have ra (g : AbsoluteGaloisGroup K) (m : A) : r g • m=g • m := by
    change q (r g) • m=g • m;rw [sq,a]
  let b := explicitMap1 _ A _ A r (AddMonoidHom.id A) continuous_id ra
  have agree : absOne B A a y.val=b (ramInflation h A (fun _ _ => rfl) y.val) := by
    obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective y.val
    rw [← ht]
    apply congrArg (H1pi _ A)
    apply Subtype.ext;funext g
    exact congrArg t.val (sq g).symm
  have back : absOne B A a y.val=x.val := by
    rw [agree,hy,← hf]
    apply congrArg (H1pi _ A)
    apply Subtype.ext;funext g
    exact congrArg f.val (hi g)
  refine ⟨⟨y.val,(absOneSha e B A a y.val).mp ?_⟩,back⟩
  rw [back];exact x.property
def stableShaEquiv (a : ∀ g : AbsoluteGaloisGroup K,∀ x : A,stageProj B g • x=g • x) :
    everyTest e B A ≃+ shaOne (absoluteLoc K e) A :=
  AddEquiv.ofBijective (((absOne B A a).comp (everyTest e B A).subtype).codRestrict _
    (fun x => (absOneSha e B A a x.val).mpr x.property))
    ⟨fun _ _ h => Subtype.ext (absOneInj B A a (congrArg Subtype.val h)),fun x => by
      obtain ⟨y,hy⟩ := absOneOnto e B A a x
      exact ⟨y,Subtype.ext hy⟩⟩
end
end MasseyResearch


open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 130000
variable {K : Type} [Field K] [NumberField K] (e : placeEmbeddings K)
    (B : Finset (Places K)) (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [ab : DistribMulAction (GalS K B) A] [cb : ContinuousSMul (GalS K B) A]
def realizationOne {U : Set (Places K)} (h : (B:Set _)⊆U)
    [au : DistribMulAction (GalS K U) A] [cu : ContinuousSMul (GalS K U) A]
    (act : ∀ g : GalS K U, ∀ m : A, transition K h g • m=g • m) :
    testsAt e B A U ≃+ arithmeticShaOne (A:=A) U e := by
  let f : testsAt e B A U →+ arithmeticShaOne (A:=A) U e :=
    ((ramInflation h A act).comp (testsAt e B A U).subtype).codRestrict _
      (fun x => (testsInflate e B A h act x.val).mpr x.property)
  apply AddEquiv.ofBijective f
  constructor
  · exact fun x y he => Subtype.ext (ramInflation_injective h A act (congrArg Subtype.val he))
  · intro x
    obtain ⟨y,hy,-⟩ := @descendArithmeticSha K _ _ (↑B) U h A _ _ _ ab au cb cu act e x
    have m := (testsInflate e B A h act y.val).mp (by rw [hy];exact x.property)
    exact ⟨⟨y.val,m⟩,Subtype.ext hy⟩
theorem stableArithmeticOne [Finite (H1 (GalS K B) A)] [DistribMulAction (AbsoluteGaloisGroup K) A]
    [ContinuousSMul (AbsoluteGaloisGroup K) A]
    (a : ∀ g : AbsoluteGaloisGroup K,∀ x : A,stageProj B g • x=g • x) :
    ∃ C : Finset (Places K),B⊆C ∧ ∀ U : Set (Places K), (C:Set _)⊆U →
      ∀ [DistribMulAction (GalS K U) A] [ContinuousSMul (GalS K U) A] (h : (B:Set _)⊆U),
      (∀ g : GalS K U, ∀ m : A, transition K h g • m=g • m) →
      Nonempty (arithmeticShaOne (A:=A) U e ≃+ shaOne (absoluteLoc K e) A) := by
  obtain ⟨C,hC,stable⟩ := finiteWitness e B A
  refine ⟨C,hC,fun U hu _ _ h act => ?_⟩
  have E : testsAt e B A U ≃+ shaOne (absoluteLoc K e) A := by
    rw [stable U hu];exact stableShaEquiv e B A a
  exact ⟨(realizationOne e B A h act).symm.trans E⟩
end
end MasseyResearch
#check @MasseyResearch.univRestrictionInverse
#print axioms MasseyResearch.univRestrictionInverse
#check @MasseyResearch.testsInflate
#print axioms MasseyResearch.testsInflate
#check @MasseyResearch.finiteWitness
#print axioms MasseyResearch.finiteWitness
#check @MasseyResearch.absOneSha
#print axioms MasseyResearch.absOneSha
#check @MasseyResearch.absOneInj
#print axioms MasseyResearch.absOneInj
#check @MasseyResearch.absOneOnto
#print axioms MasseyResearch.absOneOnto
#check @MasseyResearch.stableShaEquiv
#print axioms MasseyResearch.stableShaEquiv
#check @MasseyResearch.realizationOne
#print axioms MasseyResearch.realizationOne
#check @MasseyResearch.stableArithmeticOne
#print axioms MasseyResearch.stableArithmeticOne
