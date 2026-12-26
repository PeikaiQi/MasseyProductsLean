import Detect16
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open NumberField GroundTheory.Global MasseyResearch
noncomputable section
set_option maxHeartbeats 1500000
namespace MasseyResearch
variable (K : Type) [Field K] [NumberField K] {B U : Set (Places K)} (h : B ⊆ U)
theorem stageMono : B ⊆ U → maxUnramifiedOutside K (SeparableClosure K) B ≤ maxUnramifiedOutside K (SeparableClosure K) U := by
  intro sub
  unfold maxUnramifiedOutside
  refine iSup_le (fun L => iSup_le (fun d => iSup_le (fun ur => ?_)))
  exact le_iSup_of_le L (le_iSup_of_le d (le_iSup_of_le (fun v hv => ur v (fun a => hv (sub a))) le_rfl))

theorem restrictionQuotient (S : Set (Places K)) : Topology.IsQuotientMap (restrictionS K (SeparableClosure K) S) :=
  (restrictionS K (SeparableClosure K) S).continuous.isClosedMap.isQuotientMap
    (restrictionS K (SeparableClosure K) S).continuous (AlgEquiv.restrictNormalHom_surjective _)

include h in
theorem transitionExists : ∃ q : GalS K U →ₜ* GalS K B, ∀ σ,
    q (restrictionS K (SeparableClosure K) U σ) = restrictionS K (SeparableClosure K) B σ := by
  let u := restrictionS K (SeparableClosure K) U
  let b := restrictionS K (SeparableClosure K) B
  have sur : Function.Surjective u := (restrictionQuotient K U).surjective
  let s := Function.surjInv sur
  let f := b ∘ s
  have eq (σ) : f (u σ)=b σ := by
    apply AlgEquiv.ext;intro x;apply Subtype.ext
    let y : maxUnramifiedOutside K (SeparableClosure K) U := ⟨x.val,stageMono K h x.property⟩
    have e := congrArg (fun z : GalS K U => (z y).val) (Function.surjInv_eq sur (u σ))
    exact (AlgEquiv.restrictNormal_commutes (s (u σ)) _ x).trans
      ((AlgEquiv.restrictNormal_commutes (s (u σ)) _ y).symm.trans
      (e.trans ((AlgEquiv.restrictNormal_commutes σ _ y).trans (AlgEquiv.restrictNormal_commutes σ _ x).symm)))
  have hom (a c) : f (a*c)=f a*f c := by
    obtain ⟨x,rfl⟩ := sur a;obtain ⟨y,rfl⟩ := sur c
    rw [← map_mul,eq,eq,eq,map_mul]
  refine ⟨⟨MonoidHom.mk' f hom,?_⟩,eq⟩
  change Continuous f
  apply (restrictionQuotient K U).continuous_iff.mpr
  change Continuous (f ∘ u)
  rw [show f ∘ u = b from funext eq];exact b.continuous

def transition : GalS K U →ₜ* GalS K B := (transitionExists K h).choose

theorem transitionSpec (σ) : transition K h (restrictionS K (SeparableClosure K) U σ)=restrictionS K (SeparableClosure K) B σ :=
  (transitionExists K h).choose_spec σ

theorem transitionOnto : Function.Surjective (transition K h) := by
  intro x;obtain ⟨σ,rfl⟩ := (restrictionQuotient K B).surjective x
  exact ⟨_,transitionSpec K h σ⟩

theorem transitionSelf (S : Set (Places K)) (g : GalS K S) : transition K (Set.Subset.refl S) g=g := by
  obtain ⟨σ,rfl⟩ := (restrictionQuotient K S).surjective g
  exact transitionSpec K _ σ
end MasseyResearch
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
variable [DecidableEq (Places K)]
abbrev dimChars (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (B : Finset (Places K)) :=
  Module.finrank (ZMod p) (globalChars p K B)

def stagesWork (B U : Finset (Places K)) {n : ℕ} (xs : Fin n → globalChars p K B) :=
  ∃ h : (B : Set _) ⊆ U, MasseyDefined (fun i => (xs i).val) →
    MasseyContainsZero (fun i (g : GalS K U) => (xs i).val (transition K h g))


def uniformConclusion (B : Finset (Places K)) (S : Set (Places K)) :=
    ∃ U : globalChars p K B → Finset (Places K), (∀ a, B ⊆ U a ∧ ↑(U a) ⊆ S ∧
      (U a \ B).card ≤ 3*dimChars p K B ∧
      ∀ n (hn : 3≤n) (xs : Fin n → globalChars p K B), xs ⟨0,by omega⟩=a → stagesWork B (U a) xs) ∧
      ∃ T : Finset (Places K), B ⊆ T ∧ ↑T ⊆ S ∧ ∀ n, 3≤n → ∀ xs : Fin n → globalChars p K B, stagesWork B T xs


end MasseyResearch
namespace PhaseSixteen
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)] (e : placeEmbeddings K.1)
theorem detectedUniform (par : Odd p ∨ IsTotallyComplex K.1) (roots : hasRoots K.1 p)
    (B : Finset (Places K.1)) (above : primesOverP K.1 p ⊆ B)
    (existsB : B.Nonempty)
    (detect : ∀ v ∈ B, Function.Injective (pullChar (p:=p) (restrictedLoc K.1 e (↑B) (.inl v))))
    (S : Set (Places K.1)) (inside : (B : Set _) ⊆ S) :
    uniformConclusion (p:=p) B S := by
  have work (n) (hn : 3 ≤ n) (xs : Fin n → globalChars p K.1 B) : stagesWork B B xs := by
    refine ⟨Set.Subset.refl _,fun ds => ?_⟩
    simp only [transitionSelf]
    exact detectedStage e par roots B above existsB detect n hn _ ds
  exact ⟨fun _ => B,fun _ => ⟨Finset.Subset.refl _,inside,by simp,fun n hn xs _ => work n hn xs⟩,
    B,Finset.Subset.refl _,inside,work⟩
end PhaseSixteen
end
#check @MasseyResearch.stageMono
#print axioms MasseyResearch.stageMono
#check @MasseyResearch.restrictionQuotient
#print axioms MasseyResearch.restrictionQuotient
#check @MasseyResearch.transitionSpec
#print axioms MasseyResearch.transitionSpec
#check @MasseyResearch.transitionOnto
#print axioms MasseyResearch.transitionOnto
#check @MasseyResearch.transitionSelf
#print axioms MasseyResearch.transitionSelf
#check @MasseyResearch.stagesWork
#print axioms MasseyResearch.stagesWork
#check @MasseyResearch.uniformConclusion
#print axioms MasseyResearch.uniformConclusion
#check @PhaseSixteen.detectedUniform
#print axioms PhaseSixteen.detectedUniform
