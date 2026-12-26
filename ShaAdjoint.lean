import GroundTheory.ProfiniteCohomology.PoitouTate.Abstract
open GroundTheory.ProfCoh CategoryTheory
namespace PhaseTwelve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
attribute [local instance 2000] Rep.hV2
universe u
-- Compatibility of the ordinary pairing with a coefficient map.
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
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M]

variable (B : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep B] (f : M ⟶ B)

theorem shaStable {i : ℕ} (x : ptSha φ M i) :
    (cohomologyMap f i).hom x.val ∈ ptSha φ B i := by
  have h := cohomologyMap_globalToLocal φ
    (Aᵥ := fun v => Rep.res (φ v).toMonoidHom M) (Bᵥ := fun v => Rep.res (φ v).toMonoidHom B)
    (a := fun _ => 𝟙 _) (b := fun _ => 𝟙 _) f
    (fun v => (Rep.resFunctor (φ v).toMonoidHom).map f) (fun v => by simp) i
  rw [mem_ptSha]
  change (cohomologyMap f i ≫ ptGlobalToLocal φ B i).hom x.val = 0
  rw [h, ModuleCat.comp_apply]
  exact (congrArg _ ((mem_ptSha φ M _).mp x.property)).trans (map_zero _)

theorem forgetSquare (i : ℕ) :
    compactCohomologyResMap φ f i ≫ ptCompactToGlobal φ B i =
    ptCompactToGlobal φ M i ≫ cohomologyMap f i := by
  unfold ptCompactToGlobal compactToGlobal compactCohomologyResMap cohomologyMap
  erw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  rfl

variable [Finite M] [Finite B] [Finite D]
theorem shaAdjoint (x : ptSha φ M 1) (y : ptSha φ (dualRep D B) 2) :
    ptShaPairing φ D B t ⟨_,shaStable φ M B f x⟩ y =
    ptShaPairing φ D M t x ⟨_,shaStable φ _ _ (dualMap D f) y⟩ := by
  let c := (compactCohomologyResMap φ f 1).hom (ptShaLift φ M x)
  have hc : (⟨_,ptCompactToGlobal_mem_ptSha φ B c⟩ : ptSha φ B 1) =
      ⟨_,shaStable φ M B f x⟩ := by
    apply Subtype.ext
    change (compactCohomologyResMap φ f 1 ≫ ptCompactToGlobal φ B 1).hom (ptShaLift φ M x) = _
    rw [forgetSquare,ModuleCat.comp_apply,ptCompactToGlobal_ptShaLift]
  rw [← hc,ptShaPairing_apply,ptCompactDualMap_apply]
  unfold c
  rw [compactCupRes_compactCohomologyResMap φ (evalPairing D B) (evalPairing D M)
    f (dualMap D f) (tensorHom_evalPairing D f)]
  rfl
end
end PhaseTwelve
