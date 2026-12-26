import GSComparison
import RealComparison
import ShaAdjoint
import RealAdjoint
open GroundTheory.ProfCoh GroundTheory.Global IsDedekindDomain NumberField CategoryTheory PhaseTwelve
namespace PhaseThirteen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
attribute [local instance 2000] Rep.hV2
local notation "Ω" => AlgebraicClosure ℚ
variable {K : FiniteSubfield} (S : Set (HeightOneSpectrum (𝓞 K.1))) [Fintype S]
  (r : ∀ v : {v : InfinitePlace K.1 // v.IsReal}, Ω →ₐ[K.1] AlgebraicClosure v.1.Completion)
  (e : ∀ v : S, Ω →ₐ[K.1] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 K.1)).adicCompletion K.1))
  {N : ℕ} [NeZero N] (cover : ∀ v : HeightOneSpectrum (𝓞 K.1), (N : 𝓞 K.1) ∈ v.asIdeal → v ∈ S)
  (even : Even N) (parity : Odd N ∨ IsTotallyComplex K.1)
  (M B : Rep.{0} (ULift.{0} ℤ) (galUnramifiedOutside K.1 Ω S))
  [IsDiscreteRep M] [Finite M] [IsDiscreteRep B] [Finite B]
  (hm : ∀ m : M, N • m = 0) (hb : ∀ b : B, N • b = 0) (f : M ⟶ B)
local notation "φ" => gsFinFamily S e
local notation "ψ" => gsRealFamily S r
local notation "D" => gsRoots S N
local notation "tf" => gsCompactInv S e N parity (subsingleton_cohomology_three_gsRoots S cover parity)
local notation "tr₀" => gsTrace S r e N

include cover parity hm hb in
theorem finiteAdjoints :
    ∃ (R : ptSha φ (dualRep D B) 2 ≃+ (ptSha φ B 1 →+ QZ))
      (T : ptSha φ (dualRep D M) 2 ≃+ (ptSha φ M 1 →+ QZ)),
      (∀ y x, R x y = ptShaPairing φ D B tf y x) ∧
      (∀ y x, T x y = ptShaPairing φ D M tf y x) ∧
      Function.Bijective (ptShaPairing φ D B tf) ∧
      Function.Bijective (ptShaPairing φ D M tf) ∧
      ∀ (x : ptSha φ (dualRep D B) 2) (y : ptSha φ M 1),
        T ⟨_,shaStable φ _ _ (dualMap D f) x⟩ y =
          R x ⟨_,shaStable φ M B f y⟩ := by
  have h₁ := (poitouTate_sha_gs S e cover parity B hb).2.2
  have h₂ := (poitouTate_sha_gs S e cover parity M hm).2.2
  exact ⟨AddEquiv.ofBijective _ h₁.2, AddEquiv.ofBijective _ h₂.2,
    fun _ _ => rfl, fun _ _ => rfl, h₁.1, h₂.1,
    fun x y => (shaAdjoint φ D tf M B f y x).symm⟩

include cover even hm hb in
theorem modifiedAdjoints :
    ∃ (R : ptTSha φ ψ (dualRep D B) 2 ≃+ (ptTSha φ ψ B 1 →+ QZ))
      (T : ptTSha φ ψ (dualRep D M) 2 ≃+ (ptTSha φ ψ M 1 →+ QZ)),
      (∀ y x, R x y = ptTShaPairing φ ψ D B tr₀ y x) ∧
      (∀ y x, T x y = ptTShaPairing φ ψ D M tr₀ y x) ∧
      Function.Bijective (ptTShaPairing φ ψ D B tr₀) ∧
      Function.Bijective (ptTShaPairing φ ψ D M tr₀) ∧
      ∀ (x : ptTSha φ ψ (dualRep D B) 2) (y : ptTSha φ ψ M 1),
        T ⟨_,realStable φ ψ _ _ (dualMap D f) x⟩ y =
          R x ⟨_,realStable φ ψ M B f y⟩ := by
  have h₁ := evenSha S r e cover even B hb
  have h₂ := evenSha S r e cover even M hm
  exact ⟨AddEquiv.ofBijective _ h₁.2, AddEquiv.ofBijective _ h₂.2,
    fun _ _ => rfl, fun _ _ => rfl, h₁.1, h₂.1,
    fun x y => (realAdjoint φ ψ D tr₀ M B f y x).symm⟩
end
end PhaseThirteen
