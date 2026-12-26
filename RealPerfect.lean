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

local notation "I₀" => gsLocalInvRootsQZ S e N
local notation "J₀" => gsRealInvRootsQZ S r N
local instance (v : S) : IsDiscreteRep (Rep.res ((φ) v).toMonoidHom (dualRep D M)) :=
  isDiscreteRep_res_dualRep_of_finite D M ((φ) v)
local instance (w : {v : InfinitePlace K.1 // v.IsReal}) :
    IsDiscreteRep (Rep.res ((ψ) w).toMonoidHom (dualRep D M)) :=
  isDiscreteRep_res_dualRep_of_finite D M ((ψ) w)

open GroundTheory.ProfCoh.Involution
section Order
variable {F L : Type} [Field F] [Field L] [Algebra F L]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (u : Gal(L/F) →ₜ* G)
  (C : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep C] (ρ : Rep.res u.toMonoidHom C ⟶ galUnits.{0} F L)
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A] [Finite A]
  [FiniteDimensional F L] [IsGalois F L] (h2 : Module.finrank F L ≤ 2)
  (hN : ∀ a b : Fˣ, (a : F) ∉ Set.range (Algebra.norm F : L → F) →
    (b : F) ∉ Set.range (Algebra.norm F : L → F) →
      ((a * b : Fˣ) : F) ∈ Set.range (Algebra.norm F : L → F))
  {c : Gal(L/F)} (hG : ∀ g : Gal(L/F), g = 1 ∨ g = c) (hc : c ≠ 1)
  (hneg : (-1 : F) ∉ Set.range (Algebra.norm F : L → F))
  (hconj : ∀ ζ : galUnits.{0} F L, (∃ k : ℕ, 0 < k ∧ k • ζ = 0) → (galUnits.{0} F L).ρ c ζ = -ζ)
  (hroots : ∀ k : ℕ, 0 < k → Nonempty (galRootsOfUnity.{0} F L k ≃+ ZMod k))
  [IsDiscreteRep (galUnits.{0} F L)]
  [IsDiscreteRep (cartierDual F L (Rep.res u.toMonoidHom A))]
  (inv : cohomology (Rep.res u.toMonoidHom C) 2 →+ QZ)
  (hinv : ∀ z, inv z = realInv F L h2 hN ((cohomologyMap ρ 2).hom z))

include hG hc hneg hconj hroots hinv in
theorem perfectOrderOne {n : ℕ} [NeZero n] (hD : Nonempty (C ≃+ ZMod n))
    (hρ : Function.Injective ρ.hom) (ha : ∀ m : A, n • m = 0)
    (P : cohomology (Rep.res u.toMonoidHom A) 1 →+ cohomology (Rep.res u.toMonoidHom (dualRep C A)) 1 →+ QZ)
    (hp : ∀ x y, P x y = inv (cupPairing (resEvalPair u C A) (show 1+1=2 from rfl) x y)) :
    Function.Bijective P ∧ Function.Bijective P.flip := by
  have hf := bijective_dualToCartier u C ρ A (hroots n (Nat.pos_of_ne_zero (NeZero.ne n))) hD hρ ha
  let a := cohomologyAddEquivOfIso (Rep.isoOfBijective _ hf) 1
  let Q := realDualityPairing F L h2 hN (Rep.res u.toMonoidHom A) (show 1+1=2 from rfl)
  have key : ∀ x z, P x z = Q x (a z) := by
    intro x z
    unfold Q
    rw [hp,hinv,realDualityPairing_apply,← cupPairing_dualToCartier] <;> rfl
  have sq : ∀ x y, P x (a.symm y) = Q x y :=
    fun x y => (key x (a.symm y)).trans (congrArg (Q x) (a.apply_symm_apply y))
  exact ⟨bijective_of_pairing_eq P Q (AddEquiv.refl _) a.symm sq
    (realDualityPairing_one_bijective h2 hN hG hc hneg hconj hroots _),
    bijective_flip_of_pairing_eq P Q (AddEquiv.refl _) a.symm sq
    (realDualityPairing_one_flip_bijective h2 hN hG hc hneg hconj hroots _)⟩
end Order

include cover hm in
theorem realPerfect (w : {v : InfinitePlace K.1 // v.IsReal}) :
    Function.Bijective (ptLocalPairing ψ D M J₀ w (show 1+1=2 from rfl)) ∧
    Function.Bijective (ptLocalPairing ψ D M J₀ w (show 1+1=2 from rfl)).flip := by
  have : IsDiscreteRep (galUnits.{0} w.1.Completion (AlgebraicClosure w.1.Completion)) :=
    isDiscreteRep_galUnits
  have : IsDiscreteRep (cartierDual w.1.Completion (AlgebraicClosure w.1.Completion)
      (Rep.res ((ψ) w).toMonoidHom M)) := isDiscreteRep_cartierDual _
  exact perfectOrderOne ((ψ) w) D (gsRealRootsToUnits S r N w) M
    (infAlgClosure_finrank_le_two w.1) (infAlgClosure_mul_mem_range_norm w.1)
    (eq_one_or_eq_realConj w.1 w.2) (realConj_ne_one w.1 w.2)
    (neg_one_not_mem_range_norm_infAlgClosure w.1 w.2)
    (realConj_galUnits_of_torsion w.1 w.2) (nonempty_addEquiv_galRootsOfUnity_infAlgClosure w.1)
    ((J₀) w) (gsRealInvRootsQZ_apply S r N w)
    (nonempty_addEquiv_gsRoots_of_mem S cover) (gsRealRootsToUnits_injective S r N w) hm
    (ptLocalPairing ψ D M J₀ w (show 1+1=2 from rfl)) (fun x y => ptLocalPairing_apply _ _ _ _ _ _ x y)
end
end PhaseThirteen
