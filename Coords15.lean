import Scalar15
import Modified15
set_option quotPrecheck false
set_option linter.all false
set_option synthInstance.maxHeartbeats 70000
open GroundTheory.ProfCoh GroundTheory.Global CategoryTheory TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen NumberField IsDedekindDomain
namespace PhaseFifteen
noncomputable section
set_option maxHeartbeats 650000
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {J : Type} {L : J → Type} [∀ j, Group (L j)] [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
  (r : ∀ j, L j →ₜ* G)
  {I : Type} {F : I → Type} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)] [∀ i, IsTopologicalGroup (F i)]
  (s : ∀ i,F i →ₜ* G)
  {p : ℕ} [Fact p.Prime]
  (A B : Rep.{0} (ULift.{0} ℤ) G)
  [IsDiscreteRep A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] (act : ∀ (g : G) (x : A), g • x = A.ρ g x)
  [IsDiscreteRep B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G B] [ContinuousSMul G B] (bct : ∀ (g : G) (x : B), g • x = B.ρ g x)
include act bct in
theorem evenCoordinates (kill : ∀ x : A, p • x = 0)
    (P : ptTSha r s A 1 →+ ptTSha r s B 2 →+ rationalInvariant)
    (perf : Function.Bijective P.flip) :
    ∃ E : ↥(shaTwo r B ⊓ shaTwo s B : AddSubgroup (H2 G B)) ≃+
      (↥(shaOne r A ⊓ shaOne s A : AddSubgroup (H1 G A)) →+ ZMod p),
      ∀ x y, rationalInvariantMap (E x y) =
        P ((modifiedIsoOne r A s act).symm y) ((modifiedIsoTwo r B s bct).symm x) := by
  have k (x : ↥(shaOne r A ⊓ shaOne s A : AddSubgroup (H1 G A))) : p • x = 0 := by
    apply Subtype.ext
    change p • x.val = 0
    obtain ⟨z,h⟩ := QuotientAddGroup.mk_surjective x.val
    have hz : p • z = 0 := Subtype.ext (funext fun g => kill (z.val g))
    rw [← h]
    change p • H1pi G A z = 0
    rw [← map_nsmul,hz,map_zero]
  let a := (modifiedIsoTwo r B s bct).symm
  let b := (modifiedIsoOne r A s act).symm
  exact ⟨transportPerfect (p:=p) (X:=↥(shaTwo r B ⊓ shaTwo s B : AddSubgroup (H2 G B)))
    (Y:=↥(shaOne r A ⊓ shaOne s A : AddSubgroup (H1 G A)))
    (A:=↥(ptTSha r s B 2)) (B:=↥(ptTSha r s A 1)) a b P.flip perf k, transportedValue (p:=p) (X:=↥(shaTwo r B ⊓ shaTwo s B : AddSubgroup (H2 G B)))
    (Y:=↥(shaOne r A ⊓ shaOne s A : AddSubgroup (H1 G A)))
    (A:=↥(ptTSha r s B 2)) (B:=↥(ptTSha r s A 1)) a b P.flip perf k⟩
end
end
end PhaseFifteen
#check @PhaseFifteen.evenCoordinates
#print axioms PhaseFifteen.evenCoordinates
