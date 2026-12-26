import Orthogonality
import GroundTheory.ProfiniteCohomology.PoitouTate.PoitouTateNineTermGs
open GroundTheory.ProfCoh GroundTheory.Global IsDedekindDomain NumberField CategoryTheory
namespace PhaseTwelve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
attribute [local instance 2000] Rep.hV2
section
universe u
-- Finite-prime specialization of the imported duality package.
-- GroundTheory supplies the cohomology and duality constructions by import.
variable {G : Type u}
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- Each local group maps continuously into the global group.
variable {ι : Type u} {Hv : ι → Type u}
variable [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
variable [∀ v, IsTopologicalGroup (Hv v)]
variable (φ : ∀ v, Hv v →ₜ* G) [Fintype ι]

variable {n : ℕ} [NeZero n]
variable (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
variable (t : compactCohomologyRes φ D 3 →+ ZMod n)
variable (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]

private theorem generalCriterion (P : PoitouTateDualityHypotheses φ D t inv)
    (killed : ∀ m : M, n • m = 0)
    (x : ∀ v, cohomology (Rep.res (φ v).toMonoidHom M) 1) :
    (∀ y : cohomology (dualRep D M) 1,
      ∑ v, inv v (cupPairing (ptLocalEval φ D M v) (show 1+1=2 from rfl)
        (x v) (ptRes φ (dualRep D M) v 1 y)) = 0) ↔
    ∃ z : cohomology M 1, (ptGlobalToLocal φ M 1).hom z = x := by
  have h := (P.nineTerm M killed).2.2.2.2.1 x
  refine Iff.trans ?_ h
  constructor
  · intro vanish
    apply AddMonoidHom.ext
    intro y
    rw [ptLocalDualMap_apply, AddMonoidHom.zero_apply]
    exact vanish y
  · intro eq y
    have e := DFunLike.congr_fun eq y
    rw [ptLocalDualMap_apply, AddMonoidHom.zero_apply] at e
    exact e

private theorem generalDetected (P : PoitouTateDualityHypotheses φ D t inv)
    (killed : ∀ m : M, n • m = 0) (x : ptSha φ (dualRep D M) 2)
    (vanish : ∀ y : ptSha φ M 1, ptShaPairing φ D M t y x = 0) : x = 0 := by
  apply (P.sha M killed).2.2.2.1
  rw [map_zero]
  exact AddMonoidHom.ext vanish
end
local notation "Ω" => AlgebraicClosure ℚ
variable {K : FiniteSubfield} (S : Set (HeightOneSpectrum (𝓞 K.1))) [Fintype S]
  (e : ∀ v : S, Ω →ₐ[K.1] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 K.1)).adicCompletion K.1))
  {N : ℕ} [NeZero N] (cover : ∀ v : HeightOneSpectrum (𝓞 K.1), (N : 𝓞 K.1) ∈ v.asIdeal → v ∈ S)
  (parity : Odd N ∨ IsTotallyComplex K.1)
  (M : Rep.{0} (ULift.{0} ℤ) (galUnramifiedOutside K.1 Ω S)) [IsDiscreteRep M] [Finite M]
  (killed : ∀ m : M, N • m = 0)
local notation "φ" => gsFinFamily S e
local notation "D" => gsRoots S N
local notation "I₀" => gsLocalInvRootsQZ S e N
local instance (v : S) : IsDiscreteRep (Rep.res ((φ) v).toMonoidHom (dualRep D M)) :=
  isDiscreteRep_res_dualRep_of_finite D M ((φ) v)
include cover parity killed
theorem gsOrthogonality (x : ∀ v, cohomology (Rep.res ((φ) v).toMonoidHom M) 1) :
    (∀ y : cohomology (dualRep D M) 1, ∑ v, I₀ v
      (cupPairing (ptLocalEval φ D M v) (show 1+1=2 from rfl)
       (x v) (ptRes φ (dualRep D M) v 1 y)) = 0) ↔
    ∃ z : cohomology M 1, (ptGlobalToLocal φ M 1).hom z = x :=
  generalCriterion φ D (gsCompactInv S e N parity (subsingleton_cohomology_three_gsRoots S cover parity)) I₀ M
    (gsPoitouTateDualityHypotheses S e cover parity (gsBaseCase S e cover parity)) killed x

theorem gsShaTwoDetected (x : ptSha φ (dualRep D M) 2)
    (vanish : ∀ y : ptSha φ M 1, ptShaPairing φ D M
      (gsCompactInv S e N parity (subsingleton_cohomology_three_gsRoots S cover parity)) y x = 0) :
    x = 0 :=
  generalDetected φ D (gsCompactInv S e N parity (subsingleton_cohomology_three_gsRoots S cover parity)) I₀ M
    (gsPoitouTateDualityHypotheses S e cover parity (gsBaseCase S e cover parity)) killed x vanish
end
end PhaseTwelve
