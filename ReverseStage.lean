import OrdinaryCharacters
/- Portions adapted from Tau Ceti, Apache 2.0. Local adaptation for the arithmetic compiler.
The proof of continuity is supplied by GroundTheory with the same underlying restriction. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
namespace AlgEquiv

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- **Unramifiedness transports along an isomorphism of `R`-algebras.** For a prime `q` of `B`,
`A` is unramified over `R` at the corresponding prime `q.comap ψ` if and only if `B` is unramified
over `R` at `q`, stated for any prime `p` of `A` equal to `q.comap ψ`. -/
theorem isUnramifiedAt_iff_of_eq_comap (ψ : A ≃ₐ[R] B) {q : Ideal B} [q.IsPrime]
    {p : Ideal A} [p.IsPrime] (hp : p = q.comap ψ) :
    Algebra.IsUnramifiedAt R p ↔ Algebra.IsUnramifiedAt R q := by
  -- The transported prime is the parameter `p` with the equation `hp`, not the term `q.comap ψ`
  -- itself: `Algebra.IsUnramifiedAt` takes the primality of its ideal as an instance argument, so
  -- `rw` cannot turn a statement about `q.comap ψ` into one about `p`, while `subst` can.
  subst hp
  exact Algebra.FormallyUnramified.iff_of_equiv (IsLocalization.algEquivOfAlgEquiv
    (Localization.AtPrime (q.comap ψ)) (Localization.AtPrime q) ψ
      (Ideal.map_primeCompl_comap_of_surjective ψ ψ.surjective q))

/-- One direction of `AlgEquiv.isUnramifiedIn_iff`: the primes of `B` above `p` are the images
of the primes of `A` above `p`. -/
private theorem isUnramifiedIn_of_isUnramifiedIn (ψ : A ≃ₐ[R] B) {p : Ideal R}
    (h : Algebra.IsUnramifiedIn A p) : Algebra.IsUnramifiedIn B p := fun Q _ _ ↦
  (ψ.isUnramifiedAt_iff_of_eq_comap (Ideal.map_symm ψ.toRingEquiv)).1
    (h (Q.map ψ.symm) inferInstance inferInstance)

/-- **Unramifiedness in an algebra transports along an isomorphism of `R`-algebras.** An ideal
`p` of `R` is unramified in `A` if and only if it is unramified in `B`. -/
theorem isUnramifiedIn_iff (ψ : A ≃ₐ[R] B) (p : Ideal R) :
    Algebra.IsUnramifiedIn A p ↔ Algebra.IsUnramifiedIn B p :=
  ⟨isUnramifiedIn_of_isUnramifiedIn ψ, isUnramifiedIn_of_isUnramifiedIn ψ.symm⟩

end AlgEquiv

open NumberField IsDedekindDomain
noncomputable section
namespace TauCeti
abbrev AbsoluteGaloisGroup (K : Type) [Field K] := Gal(SeparableClosure K/K)
variable {K L : Type} [Field K] [Field L] [Algebra K L]
def absoluteGaloisGroupMap (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K :=
  ⟨GroundTheory.ProfCoh.decompHom L τ, GroundTheory.ProfCoh.continuous_decompHom τ⟩
theorem absoluteGaloisGroupMap_commutes (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (g : AbsoluteGaloisGroup L) (x : SeparableClosure K) :
    τ (absoluteGaloisGroupMap τ g x) = g (τ x) := GroundTheory.ProfCoh.decompHom_apply τ g x
end TauCeti
namespace TauCeti.RestrictedRamification

variable (K Ω : Type*) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
noncomputable def maxUnramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K Ω :=
  ⨆ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
    (_ : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal), L
abbrev galoisGroupS (S : Set (HeightOneSpectrum (𝓞 K))) :=
  maxUnramifiedOutside K Ω S ≃ₐ[K] maxUnramifiedOutside K Ω S

variable [IsGalois K Ω] (S : Set (HeightOneSpectrum (𝓞 K)))
instance stageGalois : IsGalois K (maxUnramifiedOutside K Ω S) :=
  inferInstanceAs (IsGalois K (GroundTheory.ProfCoh.maxUnramifiedOutside K Ω S))
def restrictionS : Gal(Ω/K) →ₜ* galoisGroupS K Ω S where
  toMonoidHom := AlgEquiv.restrictNormalHom (maxUnramifiedOutside K Ω S)
  continuous_toFun := InfiniteGalois.restrictNormalHom_continuous _

end TauCeti.RestrictedRamification
namespace TauCeti.RestrictedRamification
variable (K : Type) [Field K] [NumberField K]
def localToGaloisGroupS (S : Set (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    AbsoluteGaloisGroup (v.adicCompletion K) →ₜ* galoisGroupS K (SeparableClosure K) S :=
  (restrictionS K (SeparableClosure K) S).comp (absoluteGaloisGroupMap τ)

end TauCeti.RestrictedRamification
open TauCeti TauCeti.RestrictedRamification
namespace MasseyResearch
variable (K : Type) [Field K] [NumberField K]
abbrev Places := HeightOneSpectrum (𝓞 K)
abbrev GalS (S : Set (Places K)) := galoisGroupS K (SeparableClosure K) S
abbrev allPlaces := Places K ⊕ NumberField.InfinitePlace K

def placeField : allPlaces K → Type
  | .inl v => v.adicCompletion K
  | .inr w => w.Completion
instance placeFieldField (j : allPlaces K) : Field (placeField K j) := by cases j <;> dsimp [placeField] <;> infer_instance
instance placeFieldAlgebra (j : allPlaces K) : Algebra K (placeField K j) := by cases j <;> dsimp [placeField] <;> infer_instance

abbrev placeEmbeddings := ∀ v : allPlaces K, SeparableClosure K →ₐ[K] SeparableClosure (placeField K v)
def absoluteLoc (τ : placeEmbeddings K) (v : allPlaces K) := absoluteGaloisGroupMap (τ v)
def restrictedLoc (τ : placeEmbeddings K) (S : Set (Places K)) (v : allPlaces K) :=
  (restrictionS K (SeparableClosure K) S).comp (absoluteLoc K τ v)

section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
abbrev globalChars (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (S : Set (Places K)) :=
  ↥(scalarChars p (GalS K S))
variable (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
noncomputable def charLoc (S : Set (Places K)) (v : Places K) :=
  pullChar (p:=p) (localToGaloisGroupS K S v (τ v))

end
section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
abbrev oldPlaceIndex (B : Finset (Places K)) := (↥B) ⊕ NumberField.InfinitePlace K
def actualPlace {B : Finset (Places K)} (j : oldPlaceIndex B) : allPlaces K := j.map Subtype.val id
abbrev oldLocalChars (B : Finset (Places K)) (j : oldPlaceIndex B) := scalarChars p (AbsoluteGaloisGroup (placeField K (actualPlace j)))
def oldRestriction (e : placeEmbeddings K) (B A : Finset (Places K)) :
    globalChars p K (B∪A : Finset _) →ₗ[ZMod p] ((j : oldPlaceIndex B) → oldLocalChars (p:=p) B j) :=
  LinearMap.pi (fun j => pullChar (restrictedLoc K e (↑(B∪A)) (actualPlace j)))
variable (e : placeEmbeddings K) (B A : Finset (Places K))
abbrev newLocalChars (v : Places K) := scalarChars p (AbsoluteGaloisGroup (v.adicCompletion K))

end
section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable (e : placeEmbeddings K)
def finiteOrthogonality (B A : Finset (Places K)) : Prop := by
  classical
  exact ∃ (P : (j : oldPlaceIndex B) → oldLocalChars (p:=p) B j ≃ₗ[ZMod p] Module.Dual (ZMod p) (oldLocalChars (p:=p) B j))
    (Q : (v : ↥A) → newLocalChars (p:=p) v.val ≃ₗ[ZMod p] Module.Dual (ZMod p) (newLocalChars (p:=p) v.val)),
    ∀ (b : (j : oldPlaceIndex B) → oldLocalChars (p:=p) B j) (c : (v : ↥A) → newLocalChars (p:=p) v.val),
    (∀ x : globalChars p K (B∪A : Finset _), (∑ j, P j (b j) (oldRestriction e B A x j)) +
      ∑ v : ↥A, Q v (c v) (charLoc (fun q => e (.inl q)) (B∪A : Finset _) v.val x)=0) →
    ∃ d : globalChars p K (B∪A : Finset _), oldRestriction e B A d=b ∧
      ∀ v : ↥A, charLoc (fun q => e (.inl q)) (B∪A : Finset _) v.val d=c v

end
section
open NumberField.InfinitePlace
variable {K : Type} [Field K] [NumberField K] (v : NumberField.InfinitePlace K)
theorem complexPlaceTrivial (hv : v.IsComplex) : Subsingleton (AbsoluteGaloisGroup v.Completion) := by
  letI := IsAlgClosed.of_ringEquiv ℂ v.Completion (Completion.ringEquivComplexOfIsComplex hv).symm
  refine ⟨fun g h => AlgEquiv.ext (fun x => ?_)⟩
  obtain ⟨y,rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=v.Completion) (K:=SeparableClosure v.Completion)).2 x
  rw [AlgEquiv.commutes,AlgEquiv.commutes]
theorem realPlaceOrder (hv : v.IsReal) : Nat.card (AbsoluteGaloisGroup v.Completion)=2 := by
  let F := v.Completion
  let e := Completion.ringEquivRealOfIsReal hv
  letI : IsAlgClosure ℝ ℂ := ⟨inferInstance,inferInstance⟩
  letI : CharZero v.Completion := ⟨fun m n h => by
    have eq := congrArg e h
    rw [map_natCast,map_natCast] at eq
    exact_mod_cast eq⟩
  let k := IsAlgClosure.equivOfEquiv (SeparableClosure F) ℂ e
  have degree : Module.finrank F (SeparableClosure F)=2 :=
    (Algebra.finrank_eq_of_equiv_equiv e k (IsAlgClosure.equivOfEquiv_comp_algebraMap (SeparableClosure F) ℂ e).symm).trans Complex.finrank_real_complex
  haveI : FiniteDimensional F (SeparableClosure F) := Module.finite_of_finrank_pos (degree ▸ (by decide : 0<2))
  exact (IsGalois.card_aut_eq_finrank F (SeparableClosure F)).trans degree

end
end MasseyResearch
open MasseyResearch
namespace PhaseThirteen
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
variable (B A : Finset (Places K))
def finiteSplit (dis : Disjoint B A) : (↥B ⊕ ↥A) ≃ ↥(B ∪ A : Finset _) where
  toFun
    | .inl v => ⟨v.val,Finset.mem_union_left _ v.property⟩
    | .inr v => ⟨v.val,Finset.mem_union_right _ v.property⟩
  invFun v := if h : v.val ∈ B then .inl ⟨v.val,h⟩ else
    .inr ⟨v.val,(Finset.mem_union.mp v.property).resolve_left h⟩
  left_inv := by
    rintro (v|v)
    · simp [v.property]
    · simp [show v.val ∉ B from fun h => Finset.disjoint_left.mp dis h v.property]
  right_inv := by intro v; by_cases h : v.val ∈ B <;> simp [h]

theorem sumPlaces (dis : Disjoint B A) (f : ↥(B ∪ A : Finset _) → ZMod p)
    (i : InfinitePlace K → ZMod p) :
    (∑ j : oldPlaceIndex B, Sum.elim (fun v => f (finiteSplit B A dis (.inl v))) i j) +
      ∑ v : ↥A, f (finiteSplit B A dis (.inr v)) =
      (∑ v, f v) + ∑ w, i w := by
  rw [← Equiv.sum_comp (finiteSplit B A dis) f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  abel
theorem complexCharacters (v : InfinitePlace K) (hv : v.IsComplex)
    (x : scalarChars p (AbsoluteGaloisGroup v.Completion)) : x = 0 := by
  haveI := complexPlaceTrivial v hv
  apply Subtype.ext
  funext g
  have h := x.property.2 g g
  rw [Subsingleton.elim (g*g) g] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem oddRealCharacters (v : InfinitePlace K) (hv : v.IsReal) (hp : p ≠ 2)
    (x : scalarChars p (AbsoluteGaloisGroup v.Completion)) : x = 0 := by
  have hc := realPlaceOrder v hv
  haveI := Nat.finite_of_card_ne_zero (hc.trans_ne (by decide))
  apply Subtype.ext
  funext g
  have hg : g ^ Nat.card (AbsoluteGaloisGroup v.Completion) = 1 := pow_card_eq_one'
  rw [hc,sq] at hg
  have a := x.property.2 1 1
  rw [one_mul] at a
  have h0 : x.val 1 = 0 := (add_left_cancel ((add_zero _).trans a)).symm
  have h := x.property.2 g g
  rw [hg,h0,← two_mul] at h
  have hn : (2 : ZMod p) ≠ 0 := by
    have hc' : ¬ p ∣ 2 := by
      intro hd
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp hc')
  exact (mul_eq_zero.mp h.symm).resolve_left hn

end PhaseThirteen
end
#check @AlgEquiv.isUnramifiedIn_iff
#print axioms AlgEquiv.isUnramifiedIn_iff
#check @TauCeti.absoluteGaloisGroupMap
#print axioms TauCeti.absoluteGaloisGroupMap
#check @TauCeti.absoluteGaloisGroupMap_commutes
#print axioms TauCeti.absoluteGaloisGroupMap_commutes
#check @TauCeti.RestrictedRamification.stageGalois
#print axioms TauCeti.RestrictedRamification.stageGalois
#check @TauCeti.RestrictedRamification.restrictionS
#print axioms TauCeti.RestrictedRamification.restrictionS
#check @TauCeti.RestrictedRamification.localToGaloisGroupS
#print axioms TauCeti.RestrictedRamification.localToGaloisGroupS
#check @MasseyResearch.finiteOrthogonality
#print axioms MasseyResearch.finiteOrthogonality
#check @MasseyResearch.complexPlaceTrivial
#print axioms MasseyResearch.complexPlaceTrivial
#check @MasseyResearch.realPlaceOrder
#print axioms MasseyResearch.realPlaceOrder
#check @PhaseThirteen.finiteSplit
#print axioms PhaseThirteen.finiteSplit
#check @PhaseThirteen.sumPlaces
#print axioms PhaseThirteen.sumPlaces
#check @PhaseThirteen.oddRealCharacters
#print axioms PhaseThirteen.oddRealCharacters
#check @PhaseThirteen.complexCharacters
#print axioms PhaseThirteen.complexCharacters
