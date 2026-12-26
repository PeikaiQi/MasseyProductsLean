import Mixed20
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section


section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
    (e : placeEmbeddings K) (B T : Finset (Places K)) (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (GalS K B) A] [ContinuousSMul (GalS K B) A]
theorem fromSubtype {I : Type} {P : I → Prop} {S : Finset I} (h : ∀ v : ↥S,P v.val) : ∀ v∈S,P v :=
  fun v hv => h ⟨v,hv⟩
variable [DistribMulAction (GalS K (B∪T : Finset _)) A] [ContinuousSMul (GalS K (B∪T : Finset _)) A]
theorem afterDetection (act : ∀ g (x : A),enlargeMap B T g • x = g • x) (pt : rationalFiniteTate (p:=p) e B T A) (det : mixedDetected (A:=A) e B T) :
    Function.Surjective (oldRestriction (p:=p) e B T) := by
  apply mixedApprox e B T A pt
  intro d h
  exact mixedDetectedEnlargement e B T (A:=A) act det d
    (fromSubtype (S:=T) (P:=fun v => localRestrictionOne (M:=A) (restrictedLoc K e (↑(B∪T)) (.inl v)) d=0) h)
end
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)] (e : placeEmbeddings K.1)
attribute [local instance] rootTopology rootDiscrete cycloAutAction stageRootAction stageRootContinuous
section
variable (B : Finset (Places K.1))
variable (F : Type) [Field F] {ζ : F} (prim : IsPrimitiveRoot ζ p)
variable [TopologicalSpace (rootModule p F)] [DiscreteTopology (rootModule p F)]
variable [DistribMulAction (GalS K.1 B) (rootModule p F)] [ContinuousSMul (GalS K.1 B) (rootModule p F)]
local instance : Module (ZMod p) (rootModule p F) := AddCommGroup.zmodModule (rootKilled p F)
include prim in
theorem rootDetectionAt (a : globalChars p K.1 B) (ha : a≠0)
    (b : H1 (GalS K.1 B) (rootModule p F)) (hb : b≠0) :
    {v : Places K.1 | v∉B ∧ charLoc (fun v => e (.inl v)) B v a≠0 ∧ localRestrictionOne (restrictedLoc K.1 e B (.inl v)) b≠0}.Infinite := by
  classical
  let M := rootModule p F
  letI : Fintype M := Fintype.ofFinite M
  have card : Nat.card M=p := prim.card_rootsOfUnity
  let ι : ZMod p ≃+ M := (zmodAddEquivOfGenerator (IsAddCyclic.exists_generator (α:=M)).choose_spec card)
  let α := MulAction.toPermHom (GalS K.1 B) M
  let Q := α.range
  letI : Fintype Q := Fintype.ofFinite Q
  have nz : ι 1≠0 := fun h => one_ne_zero (ι.injective (h.trans ι.map_zero.symm))
  let ev (x : Q) : {z : M // z≠0} := ⟨x.val (ι 1),by
    obtain ⟨_,g,rfl⟩ := x
    exact fun hz => nz ((MulAction.injective g) (hz.trans (smul_zero g).symm))⟩
  have inj : Function.Injective ev := by
    rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ eq
    have atOne : g • ι 1=h • ι 1 := congrArg Subtype.val eq
    apply Subtype.ext;apply Equiv.ext;intro x
    obtain ⟨c,rfl⟩ := ι.surjective x
    have form : ι c=c.val • ι 1 := by rw [← map_nsmul ι,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one]
    change g • ι c=h • ι c
    rw [form,smul_comm g,smul_comm h,atOne]
  have bound : Fintype.card Q<p := by
    rw [← Nat.card_eq_fintype_card,← card]
    exact (Nat.card_le_card_of_injective ev inj).trans_lt (by classical simpa only [Nat.card_eq_fintype_card] using (Fintype.card_subtype_lt (p:=fun z : M => z≠0) (x:=0) (by simp)))
  letI : TopologicalSpace Q := ⊥
  haveI : DiscreteTopology Q := ⟨rfl⟩
  let i (u : Q) (x : M) := u.val x
  have inj' : Function.Injective i := fun _ _ h => Subtype.ext (Equiv.ext (congrFun h))
  have c' : Continuous (i ∘ α.rangeRestrict) := continuous_pi fun x =>
      (continuous_id (X:=GalS K.1 B)).smul (continuous_const (y:=x))
  have c := (continuous_of_discreteTopology (f:=Function.invFun i)).comp c'
  rw [← Function.comp_assoc, (Function.leftInverse_invFun inj').comp_eq_id,Function.id_comp] at c
  apply detectPair e B ι ⟨α.rangeRestrict,c⟩ α.rangeRestrict_surjective _ _ a ha b hb
  · exact (CharP.cast_eq_zero_iff (ZMod p) p _).not.mpr (Nat.not_dvd_of_pos_of_lt Fintype.card_pos bound)
  · intro g hg x;exact Equiv.congr_fun (congrArg Subtype.val (show α.rangeRestrict g=1 from hg)) x

end
theorem manuscriptApproximation (pt : rootPoitouTate (p:=p) e)
    (B : Finset (Places K.1)) (base : primesOverP K.1 p⊆B) (a : globalChars p K.1 B) (ha : a≠0) :
    ∃ T : Finset (Places K.1),Disjoint B T ∧ (∀ v∈T,charLoc (fun v => e (.inl v)) B v a≠0) ∧ Function.Surjective (oldRestriction (p:=p) e B T) := by
  obtain ⟨F,ζ,prim⟩ := verifiedUnramifiedRoots B base
  haveI : Finite (H1 (GalS K.1 B) (rootModule p F)) := finiteStageOne (K:=K) B _ (by
    intro v hv
    have card : Nat.card (rootModule p F)=p := prim.card_rootsOfUnity
    rw [card] at hv
    exact base ((mem_primesOverP K.1 p v).mpr hv))
  have sel := mixedSelect e B (A:=rootModule p F) a ∅ (rootDetectionAt (K:=K) e B F prim a ha)
  obtain ⟨T,hT,_,det⟩ := sel
  have dis : Disjoint B T := Finset.disjoint_left.mpr (fun {_} vb vt => (hT _ vt).2.1 vb)
  letI := pulledStageAction B T (rootModule p F)
  letI := pulledStageContinuous B T (rootModule p F)
  exact ⟨T,dis,fun v hv => (hT v hv).2.2,afterDetection e B T (rootModule p F) (fun _ _ => rfl) (pt B base F ζ prim T dis) det⟩
end
end PhaseTwenty
#check @PhaseTwenty.afterDetection
#print axioms PhaseTwenty.afterDetection
#check @PhaseTwenty.manuscriptApproximation
#print axioms PhaseTwenty.manuscriptApproximation
#check @PhaseTwenty.rootDetectionAt
#print axioms PhaseTwenty.rootDetectionAt
