import Stage15
open TauCeti TauCeti.ContCohomology MasseyResearch PhaseThirteen GroundTheory.ProfCoh CategoryTheory
namespace PhaseFifteen
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 200000
set_option quotPrecheck false
variable {p : ℕ} [Fact p.Prime]
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) :=
  DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
attribute [local instance] rootsAction bundledDiscrete
section
variable {G F : Type} [Group G] [Group F] [TopologicalSpace G] [TopologicalSpace F]
    (a : F ≃ₜ* G) {M W : Type} [AddCommGroup M] [AddCommGroup W]
    [DistribMulAction G M] [DistribMulAction G W]
def retag (G F M : Type) [AddCommGroup M] :
    InternalHom G M (ZMod p) ≃+ InternalHom F M (ZMod p) where
  toFun x := InternalHom.of F x.toAddMonoidHom
  invFun x := InternalHom.of G x.toAddMonoidHom
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem retagAct (g : F) (x : InternalHom G M (ZMod p)) :
    letI := restrictAction M a.toContinuousMonoidHom
    retag G F M (a g • x) = g • retag G F M x := by
  letI := restrictAction M a.toContinuousMonoidHom
  apply InternalHom.ext
  apply AddMonoidHom.ext
  intro m
  change x.toAddMonoidHom ((a g)⁻¹ • m) = x.toAddMonoidHom (a (g⁻¹) • m)
  rw [map_inv]

def changeArrow (f : M →+[G] W) :
    letI := restrictAction M a.toContinuousMonoidHom
    letI := restrictAction W a.toContinuousMonoidHom
    M →+[F] W := by
  letI := restrictAction M a.toContinuousMonoidHom
  letI := restrictAction W a.toContinuousMonoidHom
  exact { f.toAddMonoidHom with map_smul' := fun g x => f.map_smul (a g) x }

theorem changedContinuous [TopologicalSpace M] [ContinuousSMul G M] :
    letI := restrictAction M a.toContinuousMonoidHom
    ContinuousSMul F M := by
  letI := restrictAction M a.toContinuousMonoidHom
  exact ⟨(continuous_smul (M:=G) (X:=M)).comp ((a.continuous_toFun.comp continuous_fst).prodMk continuous_snd)⟩
end

end
end PhaseFifteen
#check @PhaseFifteen.retag
#print axioms PhaseFifteen.retag
#check @PhaseFifteen.retagAct
#print axioms PhaseFifteen.retagAct
#check @PhaseFifteen.changeArrow
#print axioms PhaseFifteen.changeArrow
#check @PhaseFifteen.changedContinuous
#print axioms PhaseFifteen.changedContinuous
