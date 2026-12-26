import GroundTheory.ProfiniteCohomology.PoitouTate.Abstract
open GroundTheory.ProfCoh CategoryTheory
namespace PhaseTwelve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
attribute [local instance 2000] Rep.hV2
universe u
-- Scalar tests extracted from the compact-group duality hypotheses.
-- GroundTheory supplies the cohomology and duality constructions by import.
variable {G : Type u}
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]

-- Each local group maps continuously into the global group.
variable {ι : Type u} {Hv : ι → Type u}
variable [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
variable [∀ v, IsTopologicalGroup (Hv v)]
variable [∀ v, CompactSpace (Hv v)]
variable (φ : ∀ v, Hv v →ₜ* G) [Fintype ι]

variable {n : ℕ} [NeZero n]
variable (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
variable (t : compactCohomologyRes φ D 3 →+ ZMod n)
variable (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]

theorem localSumCriterion (P : PoitouTateHypotheses φ D t inv)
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

theorem shaTwoDetected (P : PoitouTateHypotheses φ D t inv)
    (killed : ∀ m : M, n • m = 0) (x : ptSha φ (dualRep D M) 2)
    (vanish : ∀ y : ptSha φ M 1, ptShaPairing φ D M t y x = 0) : x = 0 := by
  apply (P.sha M killed).2.2.2.1
  rw [map_zero]
  exact AddMonoidHom.ext vanish
end
end PhaseTwelve
