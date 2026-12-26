import GroundTheory.ProfiniteCohomology.PoitouTate.RealEvenHyp
open GroundTheory.ProfCoh GroundTheory.Global IsDedekindDomain NumberField CategoryTheory
namespace PhaseTwelve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
attribute [local instance 2000] Rep.hV2
local notation "Ω" => AlgebraicClosure ℚ
variable {K : FiniteSubfield} (S : Set (HeightOneSpectrum (𝓞 K.1))) [Fintype S]
  (r : ∀ v : {v : InfinitePlace K.1 // v.IsReal}, Ω →ₐ[K.1] AlgebraicClosure v.1.Completion)
  (e : ∀ v : S, Ω →ₐ[K.1] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 K.1)).adicCompletion K.1))
  {N : ℕ} [NeZero N] (cover : ∀ v : HeightOneSpectrum (𝓞 K.1), (N : 𝓞 K.1) ∈ v.asIdeal → v ∈ S)
  (even : Even N)
  (M : Rep.{0} (ULift.{0} ℤ) (galUnramifiedOutside K.1 Ω S)) [IsDiscreteRep M] [Finite M]
  (killed : ∀ m : M, N • m = 0)
local notation "φ" => gsFinFamily S e
local notation "ψ" => gsRealFamily S r
local notation "D" => gsRoots S N
include cover even killed
theorem evenExact :
    Function.Exact (ptTGlobalToLocal φ ψ M 1).hom
      (ptTLocalDualMap φ ψ D M (gsLocalInvRootsQZ S e N) (gsRealInvRootsQZ S r N)
        (show 1 + 1 = 2 from rfl)) :=
  ((gsEvenTatePoitouTateHypotheses S r e cover even).nineTerm M killed).2.2.2.2.1

theorem evenSha :
    Function.Bijective (ptTShaPairing φ ψ D M (gsTrace S r e N)) ∧
    Function.Bijective (ptTShaPairing φ ψ D M (gsTrace S r e N)).flip :=
  ((gsEvenTatePoitouTateHypotheses S r e cover even).sha M killed).2.2
end
end PhaseTwelve
