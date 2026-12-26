import Coords15
set_option quotPrecheck false
set_option linter.all false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 35000
open GroundTheory.ProfCoh GroundTheory.Global CategoryTheory TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen NumberField IsDedekindDomain
namespace PhaseFifteen
noncomputable section
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {J : Type} {L : J → Type} [∀ j, Group (L j)] [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
  (r : ∀ j, L j →ₜ* G)
  {I : Type} {F : I → Type} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)] [∀ i, IsTopologicalGroup (F i)]
  (s : ∀ i,F i →ₜ* G)
  {p : ℕ} [Fact p.Prime]
  (A B : Rep.{0} (ULift.{0} ℤ) G)
  [IsDiscreteRep A] [IsDiscreteRep B]
def realizesEven (P : ptTSha r s A 1 →+ ptTSha r s B 2 →+ rationalInvariant) (n : ℕ) [Fact n.Prime] : Prop :=
  ∀ [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]
  (act : ∀ (g : G) (x : A), g • x = A.ρ g x)
  [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B]
  (bct : ∀ (g : G) (x : B), g • x = B.ρ g x),
    ∃ E : ↥(shaTwo r B ⊓ shaTwo s B : AddSubgroup (H2 G B)) ≃+
      (↥(shaOne r A ⊓ shaOne s A : AddSubgroup (H1 G A)) →+ ZMod n),
      ∀ x y, rationalInvariantMap (E x y) =
        P ((modifiedIsoOne r A s act).symm y) ((modifiedIsoTwo r B s bct).symm x)
theorem realizesEvenOfPerfect (kill : ∀ x : A, p • x = 0)
    (P : ptTSha r s A 1 →+ ptTSha r s B 2 →+ rationalInvariant)
    (perf : Function.Bijective P.flip) : realizesEven r s A B P p := by
  intro _ _ _ _ act _ _ _ _ bct
  exact evenCoordinates r s A B act bct kill P perf
end
set_option autoImplicit false
local notation "Ω" => AlgebraicClosure ℚ
variable {K : FiniteSubfield} (S : Set (HeightOneSpectrum (𝓞 K.1))) [Fintype S]
  (r : ∀ v : {v : InfinitePlace K.1 // v.IsReal}, Ω →ₐ[K.1] AlgebraicClosure v.1.Completion)
  (e : ∀ v : S, Ω →ₐ[K.1] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 K.1)).adicCompletion K.1))
  {p : ℕ} [Fact p.Prime] (cover : ∀ v : HeightOneSpectrum (𝓞 K.1), (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ S)
  (even : Even p)

local notation "φ" => gsFinFamily S e
local notation "ψ" => gsRealFamily S r
local notation "D" => gsRoots S p
variable (A : Rep.{0} (ULift.{0} ℤ) (galUnramifiedOutside K.1 Ω S)) [IsDiscreteRep A] [Finite A]
local notation "B" => dualRep D A
include cover even in
theorem evenArithmetic (kill : ∀ x : A, p • x = 0) :
    letI : IsDiscreteRep (dualRep (gsRoots S p) A) := isDiscreteRep_dualRep (gsRoots S p) A
    realizesEven φ ψ A B (ptTShaPairing φ ψ D A (gsTrace S r e p)) p := by
  letI : IsDiscreteRep (dualRep (gsRoots S p) A) := isDiscreteRep_dualRep (gsRoots S p) A
  intro _ _ _ _ act _ _ _ _ bct
  exact realizesEvenOfPerfect (p:=p) (gsFinFamily S e) (gsRealFamily S r) A
    (dualRep (gsRoots S p) A) kill _ (PhaseTwelve.evenSha S r e cover even A kill).2 act bct
end
end PhaseFifteen
#check @PhaseFifteen.realizesEven
#print axioms PhaseFifteen.realizesEven
#check @PhaseFifteen.realizesEvenOfPerfect
#print axioms PhaseFifteen.realizesEvenOfPerfect
#check @PhaseFifteen.evenArithmetic
#print axioms PhaseFifteen.evenArithmetic
