import Maps15
import RealComparison
set_option linter.all false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 250000
open GroundTheory.ProfCoh CategoryTheory TauCeti TauCeti.ContCohomology MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 3000000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {J : Type} {L : J → Type} [∀ j, Group (L j)] [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
  (r : ∀ j, L j →ₜ* G)
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] (act : ∀ (g : G) (x : A), g • x = A.ρ g x)
  {I : Type} {F : I → Type} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)] [∀ i, IsTopologicalGroup (F i)]
  (s : ∀ i,F i →ₜ* G)

theorem modifiedIntersection (n : ℕ) :
    ptTSha r s A n = ptSha r A n ⊓ ptSha s A n := by
  ext x
  rw [mem_ptTSha,AddSubgroup.mem_inf,mem_ptSha,mem_ptSha]
  exact Prod.ext_iff

include act in
theorem modifiedKernelOne (x : cohomology A 1) :
    x ∈ ptTSha r s A 1 ↔ (compareOne A act).choose x ∈ shaOne r A ⊓ shaOne s A := by
  rw [modifiedIntersection,AddSubgroup.mem_inf,AddSubgroup.mem_inf,
    kernelOne r A act,kernelOne s A act]

def modifiedIsoOne (ha : ∀ (g : G) (x : A), g • x = A.ρ g x) :
    ptTSha r s A 1 ≃+ ↥(shaOne r A ⊓ shaOne s A : AddSubgroup (H1 G A)) where
  toFun x := ⟨_,(modifiedKernelOne r A ha s x.val).mp x.property⟩
  invFun y := ⟨(compareOne A ha).choose.symm y.val,
    (modifiedKernelOne r A ha s _).mpr (by rw [AddEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext ((compareOne A ha).choose.symm_apply_apply _)
  right_inv x := Subtype.ext ((compareOne A ha).choose.apply_symm_apply _)
  map_add' x y := Subtype.ext ((compareOne A ha).choose.map_add _ _)

include act in
theorem modifiedKernelTwo (x : cohomology A 2) :
    x ∈ ptTSha r s A 2 ↔ (compareTwo A act).choose x ∈ shaTwo r A ⊓ shaTwo s A := by
  rw [modifiedIntersection,AddSubgroup.mem_inf,AddSubgroup.mem_inf,
    kernelTwo r A act,kernelTwo s A act]

def modifiedIsoTwo (ha : ∀ (g : G) (x : A), g • x = A.ρ g x) :
    ptTSha r s A 2 ≃+ ↥(shaTwo r A ⊓ shaTwo s A : AddSubgroup (H2 G A)) where
  toFun x := ⟨_,(modifiedKernelTwo r A ha s x.val).mp x.property⟩
  invFun y := ⟨(compareTwo A ha).choose.symm y.val,
    (modifiedKernelTwo r A ha s _).mpr (by rw [AddEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext ((compareTwo A ha).choose.symm_apply_apply _)
  right_inv x := Subtype.ext ((compareTwo A ha).choose.apply_symm_apply _)
  map_add' x y := Subtype.ext ((compareTwo A ha).choose.map_add _ _)
end
end PhaseThirteen

#check @PhaseThirteen.modifiedIntersection
#print axioms PhaseThirteen.modifiedIntersection
#check @PhaseThirteen.modifiedKernelOne
#print axioms PhaseThirteen.modifiedKernelOne
#check @PhaseThirteen.modifiedKernelTwo
#print axioms PhaseThirteen.modifiedKernelTwo
#check @PhaseThirteen.modifiedIsoOne
#print axioms PhaseThirteen.modifiedIsoOne
#check @PhaseThirteen.modifiedIsoTwo
#print axioms PhaseThirteen.modifiedIsoTwo
