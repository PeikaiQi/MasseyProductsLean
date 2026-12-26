import Root20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch PhaseSeventeen
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (e : placeEmbeddings K) (B T : Finset (Places K)) {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (GalS K B) A] [ContinuousSMul (GalS K B) A]
    [DecidableEq (Places K)]
abbrev mixedDetected := ∀ x : H1 (GalS K B) A,
    (∀ v∈T,localRestrictionOne (restrictedLoc K e B (.inl v)) x=0) → x=0
theorem mixedSelect [Finite A] [Finite (H1 (GalS K B) A)] (a : globalChars p K B) (avoid : Finset (Places K))
    (hits : ∀ b : H1 (GalS K B) A,b≠0 →
      {v : Places K | v∉B ∧ charLoc (fun v => e (.inl v)) B v a≠0 ∧ localRestrictionOne (restrictedLoc K e B (.inl v)) b≠0}.Infinite) :
    ∃ T : Finset (Places K),(∀ v∈T,v∉avoid ∧ v∉B ∧ charLoc (fun v => e (.inl v)) B v a≠0) ∧
      T.card ≤ Nat.card (H1 (GalS K B) A) ∧ mixedDetected (A:=A) e B T := by
  classical

  let L := {x : H1 (GalS K B) A // x≠0}
  letI : Fintype L := Fintype.ofFinite L
  choose v hv using fun x : L => ((hits x x.property).sdiff avoid.finite_toSet).nonempty
  refine ⟨Finset.univ.image v,?_,?_,?_⟩
  · intro j hj;obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨(hv x).2,(hv x).1.1,(hv x).1.2.1⟩
  · exact Finset.card_image_le.trans ((Finset.card_univ.trans Nat.card_eq_fintype_card.symm).le.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective))
  · intro x kill;by_contra ne
    let y : L := ⟨x,ne⟩
    exact (hv y).1.2.2 (kill (v y) (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩))
variable [DistribMulAction (GalS K (B∪T : Finset _)) A] [ContinuousSMul (GalS K (B∪T : Finset _)) A]
    (act : ∀ (g : GalS K (B∪T : Finset _)) (x : A),transition K (show (B:Set _)⊆(↑(B∪T):Set _) from Finset.subset_union_left) g • x=g • x)
include act in
theorem mixedDetectedEnlargement (det : mixedDetected (A:=A) e B T) (d : H1 (GalS K (B∪T : Finset _)) A)
    (zero : ∀ v∈T,localRestrictionOne (restrictedLoc K e (↑(B∪T)) (.inl v)) d=0) : d=0 := by
  let U := B∪T
  have h : (B:Set _)⊆(U:Set (Places K)) := Finset.subset_union_left
  obtain ⟨f,hf⟩ := QuotientAddGroup.mk_surjective d
  have eq : H1pi _ _ f=d := hf
  obtain ⟨b,back⟩ := chosenInertiaDescent h act (fun v => e (.inl v)) f (fun v vu vb =>
    principalInertiaZero h act f.val v vb (e (.inl v)) ((restrictedClassZero _ f).mp (eq ▸ zero v ((Finset.mem_union.mp vu).resolve_left vb))))
  have lift : ramInflation h A act (H1pi _ _ b)=d := by
    change ramInflation h A act (b : H1 (GalS K B) A)=d
    rw [ramInflation,explicitMap1_mk,← eq]
    exact congrArg (H1pi _ A) (Subtype.ext (funext back))

  have bz : H1pi _ _ b=0 := by
    apply det
    intro v hv
    apply (restrictedClassZero _ b).mpr
    obtain ⟨a,ha⟩ := (restrictedClassZero _ f).mp (eq.symm ▸ zero v hv)
    refine ⟨a,fun g => ?_⟩
    have e' : transition K h (restrictedLoc K e (↑U) (.inl v) g)=restrictedLoc K e B (.inl v) g :=
      transitionSpec K h (absoluteLoc K e (.inl v) g)
    rw [← e',back,act,ha]
  rw [← lift,bz,map_zero]
end
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem separatedProductSurjective {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module (ZMod p) V]
    {X Y : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module (ZMod p) (X i)] [∀ i,AddCommGroup (Y i)]
    (l : V →ₗ[ZMod p] ((i : I) → X i)) (P : ∀ i,Y i ≃+ Module.Dual (ZMod p) (X i))
    (sep : ∀ b : (i : I) → Y i,(∀ x : V,∑ i,P i (b i) (l x i)=0) → ∀ i,b i=0) : Function.Surjective l := by
  by_contra no
  obtain ⟨f,nz,hf⟩ := l.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (fun eq => no (LinearMap.range_eq_top.mp eq)))
  let b (j : I) := (P j).symm (f.comp (LinearMap.single (ZMod p) X j))
  have total (x : (j : I) → X j) : (∑ j,P j (b j) (x j))=f x := by
    simp only [b,AddEquiv.apply_symm_apply,LinearMap.comp_apply,← map_sum]
    apply congrArg f;change (∑ j, Pi.single j (x j))=x
    funext k;simp [Finset.sum_apply,Pi.single_apply]
  have bz := sep b (fun x => (total _).trans (hf ⟨x,rfl⟩))
  apply nz;apply LinearMap.ext;intro x;change f x=0
  rw [← total];simp [bz]

end
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
    (e : placeEmbeddings K) (B T : Finset (Places K))
    (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (GalS K (B∪T : Finset _)) A] [ContinuousSMul (GalS K (B∪T : Finset _)) A]
def mixedPTCoordinates (P : mixedOldPair (p:=p) e B T A) (Q : mixedNewPair (p:=p) e B T A) :=
  ∀ (b : (j : oldPlaceIndex B) → Module.Dual (ZMod p) (oldLocalChars (p:=p) B j))
    (c : (v : ↥T) → Module.Dual (ZMod p) (newLocalChars (p:=p) v.val)),
    (∀ x : globalChars p K (B∪T : Finset _),(∑ j,b j (oldRestriction e B T x j))+
      ∑ v : ↥T,c v (charLoc (fun q => e (.inl q)) (B∪T : Finset _) v.val x)=0) →
    ∃ d : H1 (GalS K (B∪T : Finset _)) A,
      (∀ j,P j (localRestrictionOne (restrictedLoc K e (↑(B∪T)) (actualPlace j)) d)=b j) ∧
      ∀ v : ↥T,Q v (localRestrictionOne (restrictedLoc K e (↑(B∪T)) (.inl v.val)) d)=c v
theorem finitePairingApproximation {I J V H : Type} [Fintype I] [DecidableEq I] [Fintype J] [AddCommGroup V] [Module (ZMod p) V] [Zero H]
    {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module (ZMod p) (X i)]
    {Y : J → Type} [∀ i,AddCommGroup (Y i)] [∀ i,Module (ZMod p) (Y i)]
    (l : V →ₗ[ZMod p] ((i : I) → X i)) (m : V → (j : J) → Y j)
    (old : H → (i : I) → Module.Dual (ZMod p) (X i)) (newLoc : H → (j : J) → Module.Dual (ZMod p) (Y j))
    (oz : ∀ i,old 0 i=0) (kill : ∀ d,(∀ j,newLoc d j=0) → d=0)
    (pt : ∀ (b : (i : I) → Module.Dual (ZMod p) (X i)) (c : (j : J) → Module.Dual (ZMod p) (Y j)),(∀ x : V,(∑ i,(b i : Module.Dual (ZMod p) (X i)) (l x i))+
      ∑ j,(c j : Module.Dual (ZMod p) (Y j)) (m x j)=0) → ∃ d,(∀ i,old d i=b i) ∧ ∀ j,newLoc d j=c j) :
    Function.Surjective l := by
  apply separatedProductSurjective l (fun _ => AddEquiv.refl _)
  intro b annih
  obtain ⟨d,hd,away⟩ := pt b 0 (fun x => by simpa using annih x)
  rw [kill d away] at hd
  exact fun j => (hd j).symm.trans (oz j)
theorem coordZero20 {H X Y : Type} [AddCommGroup H] [AddCommGroup X] [AddCommGroup Y]
    (l : H →+ X) (q : X ≃+ Y) : q (l 0)=0 :=
  (congrArg q l.map_zero).trans q.map_zero

theorem coordInj {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (q : X ≃+ Y) (x : X) (h : q x=0) : x=0 :=
  q.injective (h.trans q.map_zero.symm)

set_option maxHeartbeats 450000 in
theorem mixedApproximation (P : mixedOldPair (p:=p) e B T A) (Q : mixedNewPair (p:=p) e B T A)
    (pt : mixedPTCoordinates e B T A P Q)
    (kill : ∀ d : H1 (GalS K (B∪T : Finset _)) A,(∀ v : ↥T,localRestrictionOne (M:=A) (restrictedLoc K e (↑(B∪T)) (.inl v.val)) d=0) → d=0) :
    Function.Surjective (oldRestriction (p:=p) e B T) := by
  classical
  refine finitePairingApproximation (H:=H1 (GalS K (B∪T : Finset _)) A) (X:=fun j => ↥(oldLocalChars (p:=p) B j)) (Y:=fun v : ↥T => ↥(newLocalChars (p:=p) v.val)) (oldRestriction e B T)
    (fun x (v : ↥T) => charLoc (fun q => e (.inl q)) (B∪T : Finset _) v.val x)
    (fun d j => P j (localRestrictionOne (M:=A) (restrictedLoc K e (↑(B∪T)) (actualPlace j)) d))
    (fun d v => Q v (localRestrictionOne (M:=A) (restrictedLoc K e (↑(B∪T)) (.inl v.val)) d))
    ?_ ?_ pt
  · intro j
    exact coordZero20 (localRestrictionOne (M:=A) (restrictedLoc K e (↑(B∪T)) (actualPlace j))) (P j)
  · intro d h
    apply kill d
    intro v
    exact coordInj (Q v) (localRestrictionOne (M:=A) (restrictedLoc K e (↑(B∪T)) (.inl v.val)) d) (h v)

def finiteTateFor := ∃ (P : mixedOldPair (p:=p) e B T A) (Q : mixedNewPair (p:=p) e B T A),mixedPTCoordinates e B T A P Q
theorem rationalTateCoordinates (pt : rationalFiniteTate (p:=p) e B T A) : finiteTateFor (p:=p) e B T A := by
  obtain ⟨P,Q,orth⟩ := pt
  refine ⟨P,Q,?_⟩;intro b c annih
  obtain ⟨d,od,nd⟩ := orth (fun j => (P j).symm (b j)) (fun v => (Q v).symm (c v)) (fun x => by
    simp only [AddEquiv.apply_symm_apply,← map_sum,← map_add,annih x,map_zero])
  exact ⟨d,fun j => (congrArg (P j) (od j)).trans ((P j).apply_symm_apply _),fun v => (congrArg (Q v) (nd v)).trans ((Q v).apply_symm_apply _)⟩

theorem mixedApprox (pair : rationalFiniteTate (p:=p) e B T A) 
    (kill : ∀ d : H1 (GalS K (B∪T : Finset _)) A,(∀ v : ↥T,localRestrictionOne (M:=A) (restrictedLoc K e (↑(B∪T)) (.inl v.val)) d=0) → d=0) :
    Function.Surjective (oldRestriction (p:=p) e B T) := by
  classical
  obtain ⟨P,Q,orth⟩ := rationalTateCoordinates e B T A pair
  exact mixedApproximation e B T A P Q orth kill
end
end PhaseTwenty
#check @PhaseTwenty.mixedDetected
#print axioms PhaseTwenty.mixedDetected
#check @PhaseTwenty.mixedSelect
#print axioms PhaseTwenty.mixedSelect
#check @PhaseTwenty.mixedDetectedEnlargement
#print axioms PhaseTwenty.mixedDetectedEnlargement
#check @PhaseTwenty.separatedProductSurjective
#print axioms PhaseTwenty.separatedProductSurjective
#check @PhaseTwenty.mixedPTCoordinates
#print axioms PhaseTwenty.mixedPTCoordinates
#check @PhaseTwenty.finitePairingApproximation
#print axioms PhaseTwenty.finitePairingApproximation
#check @PhaseTwenty.mixedApproximation
#print axioms PhaseTwenty.mixedApproximation
#check @PhaseTwenty.finiteTateFor
#print axioms PhaseTwenty.finiteTateFor
#check @PhaseTwenty.rationalTateCoordinates
#print axioms PhaseTwenty.rationalTateCoordinates
#check @PhaseTwenty.mixedApprox
#print axioms PhaseTwenty.mixedApprox
#check @PhaseTwenty.coordZero20
#print axioms PhaseTwenty.coordZero20
#check @PhaseTwenty.coordInj
#print axioms PhaseTwenty.coordInj
