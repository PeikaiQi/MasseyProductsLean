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

include cover hm in
theorem finitePerfect (v : S) :
    Function.Bijective (ptLocalPairing φ D M I₀ v (show 1+1=2 from rfl)) :=
  bijective_gsLocalPairing S e N (nonempty_addEquiv_gsRoots_of_mem S cover) M hm v _

include cover parity hm in
theorem finiteImage (x : ∀ v, cohomology (Rep.res ((φ) v).toMonoidHom M) 1) :
    (∀ y : cohomology (dualRep D M) 1, ∑ v,
      ptLocalPairing φ D M I₀ v (show 1+1=2 from rfl)
       (x v) (ptRes φ (dualRep D M) v 1 y) = 0) ↔
    ∃ z : cohomology M 1, (ptGlobalToLocal φ M 1).hom z = x := by
  simp only [ptLocalPairing_apply]
  exact gsOrthogonality S e cover parity M hm x

include cover even hm in
theorem modifiedImage (x : ptTLocal φ ψ M 1) :
    (∀ y : cohomology (dualRep D M) 1, (∑ v,
      ptLocalPairing φ D M I₀ v (show 1+1=2 from rfl)
       (x.1 v) (ptRes φ (dualRep D M) v 1 y)) +
      (∑ w, ptLocalPairing ψ D M J₀ w (show 1+1=2 from rfl)
       (x.2 w) (ptRes ψ (dualRep D M) w 1 y)) = 0) ↔
    ∃ z : cohomology M 1, (ptTGlobalToLocal φ ψ M 1).hom z = x := by
  refine Iff.trans ?_ (evenExact S r e cover even M hm x)
  constructor
  · intro vanish
    apply AddMonoidHom.ext
    intro y
    exact (ptTLocalDualMap_apply φ ψ D M I₀ J₀ (show 1+1=2 from rfl) x y).trans (vanish y)
  · intro eq y
    exact (ptTLocalDualMap_apply φ ψ D M I₀ J₀ (show 1+1=2 from rfl) x y).symm.trans
      (DFunLike.congr_fun eq y)
end
end PhaseThirteen
