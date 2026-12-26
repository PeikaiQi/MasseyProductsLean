import GroundTheory.ProfiniteCohomology.PoitouTate.RealDefs
open GroundTheory.ProfCoh CategoryTheory
namespace PhaseTwelve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
attribute [local instance 2000] Rep.hV2

-- Compatibility of the Tate-modified pairing with a coefficient map.
-- GroundTheory supplies the cohomology and duality constructions by import.
variable {G : Type}
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- Each local group maps continuously into the global group.
variable {ι : Type} {Hv : ι → Type}
variable [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
variable [∀ v, IsTopologicalGroup (Hv v)]
variable (φ : ∀ v, Hv v →ₜ* G) [Fintype ι]

-- The archimedean family enters only the modified complex.
variable {κ : Type} {F : κ → Type}
variable [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
variable [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)]
variable (ψ : ∀ w, F w →ₜ* G) [Fintype κ]

variable {n : ℕ} [NeZero n]
variable (D : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep D]
variable (t : tateCompactCohomologyRes φ ψ D 3 →+ ZMod n)
variable (M : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep M]

variable (B : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep B] (f : M ⟶ B)

theorem realStable {i : ℕ} (x : ptTSha φ ψ M i) :
    (cohomologyMap f i).hom x.val ∈ ptTSha φ ψ B i := by
  have h := cohomologyMap_tateGlobalToLocal φ ψ
    (Aᵥ := fun v => Rep.res (φ v).toMonoidHom M) (Bᵥ := fun v => Rep.res (φ v).toMonoidHom B)
    (Aᵣ := fun w => Rep.res (ψ w).toMonoidHom M) (Bᵣ := fun w => Rep.res (ψ w).toMonoidHom B)
    (a := fun _ => 𝟙 _) (b := fun _ => 𝟙 _) (ar := fun _ => 𝟙 _) (br := fun _ => 𝟙 _) f
    (fun v => (Rep.resFunctor (φ v).toMonoidHom).map f)
    (fun w => (Rep.resFunctor (ψ w).toMonoidHom).map f) (fun v => by simp) (fun w => by simp) i
  rw [mem_ptTSha]
  change (cohomologyMap f i ≫ ptTGlobalToLocal φ ψ B i).hom x.val = 0
  rw [h, ModuleCat.comp_apply]
  exact (congrArg _ ((mem_ptTSha φ ψ M _).mp x.property)).trans (map_zero _)

theorem realForgetSquare (i : ℕ) :
    tateCompactCohomologyResMap φ ψ f i ≫ ptTToGlobal φ ψ B i =
    ptTToGlobal φ ψ M i ≫ cohomologyMap f i := by
  unfold ptTToGlobal tateToGlobal tateCompactCohomologyResMap cohomologyMap
  erw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  rfl

variable [Finite M] [Finite B] [Finite D]
theorem realAdjoint (x : ptTSha φ ψ M 1) (y : ptTSha φ ψ (dualRep D B) 2) :
    ptTShaPairing φ ψ D B t ⟨_,realStable φ ψ M B f x⟩ y =
    ptTShaPairing φ ψ D M t x ⟨_,realStable φ ψ _ _ (dualMap D f) y⟩ := by
  let c := (tateCompactCohomologyResMap φ ψ f 1).hom (ptTShaLift φ ψ M x)
  have hc : (⟨_,ptTToGlobal_mem_ptTSha φ ψ B (r:=0) c⟩ : ptTSha φ ψ B 1) =
      ⟨_,realStable φ ψ M B f x⟩ := by
    apply Subtype.ext
    change (tateCompactCohomologyResMap φ ψ f 1 ≫ ptTToGlobal φ ψ B 1).hom (ptTShaLift φ ψ M x) = _
    rw [realForgetSquare,ModuleCat.comp_apply,ptTToGlobal_ptTShaLift]
  rw [← hc,ptTShaPairing_apply,ptTCompactDualMap_apply]
  unfold c
  rw [tateCompactCupRes_tateCompactCohomologyResMap φ ψ (evalPairing D B) (evalPairing D M)
    f (dualMap D f) (tensorHom_evalPairing D f)]
  rfl
end
end PhaseTwelve
