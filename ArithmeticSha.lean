import ArithmeticImages
open GroundTheory.ProfCoh GroundTheory.Global IsDedekindDomain NumberField CategoryTheory
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 2200000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {J : Type} {H : J → Type} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
  [∀ j, IsTopologicalGroup (H j)] [∀ j, CompactSpace (H j)] (r : ∀ j,H j →ₜ* G) [Fintype J]

variable {p : ℕ} [Fact p.Prime] (D : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep D] [Finite D]
  (t : compactCohomologyRes r D 3 →+ ZMod p)
def shaInput : Prop :=
  ∀ (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A] [Finite A],
    (∀ a : A,p • a = 0) → Function.Bijective (ptShaPairing r D A t).flip
def shaData {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {J : Type} {H : J → Type} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
  [∀ j, IsTopologicalGroup (H j)] [∀ j, CompactSpace (H j)] (r : ∀ j,H j →ₜ* G) [Fintype J]
  (A : Rep.{0} (ULift.{0} ℤ) G) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ hd : IsDiscreteRep A, letI := hd;
    ∃ hf : Finite A, letI := hf;
    ∃ (t : compactCohomologyRes r A 3 →+ ZMod p), shaInput r A t
end
end PhaseThirteen

namespace PhaseFourteen
noncomputable section
attribute [local instance 2000] Rep.hV2
local notation "Ω" => AlgebraicClosure ℚ
variable {K : FiniteSubfield} (S : Set (HeightOneSpectrum (𝓞 K.1))) [Fintype S]
  (e : ∀ v : S, Ω →ₐ[K.1] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 K.1)).adicCompletion K.1))
  {p : ℕ} [Fact p.Prime] (cover : ∀ v : HeightOneSpectrum (𝓞 K.1), (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ S)
  (parity : Odd p ∨ IsTotallyComplex K.1)
local notation "φ" => gsFinFamily S e
local notation "D" => gsRoots S p

def traceAt := gsCompactInv S e p parity (subsingleton_cohomology_three_gsRoots S cover parity)

theorem traceCoordinates (x : compactCohomologyRes φ D 3) :
    let t := traceAt S e cover parity
    p • zmodToQZ p (t x) = 0 ∧
    (∀ a : ZMod p, zmodToQZ p a = zmodToQZ p (t x) ↔ a = t x) ∧
    (∀ m : ℤ, (m : ZMod p) = t x → zmodToQZ p (t x) = QZ.mk (m / p)) := by
  dsimp only
  refine ⟨?_,fun _ => zmodToQZ_injective.eq_iff,?_⟩
  · rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self,zero_mul,map_zero]
  · intro m hm
    rw [← hm,zmodToQZ_intCast]

theorem shaAt : PhaseThirteen.shaInput φ D (traceAt S e cover parity) := by
  intro A hd hf ha
  exact (poitouTate_sha_gs S e cover parity A ha).2.2.2

include cover parity in
theorem concreteSha : PhaseThirteen.shaData φ D p := by
  exact ⟨isDiscreteRep_gsRoots S p,finite_of_nonempty_addEquiv (nonempty_addEquiv_gsRoots_of_mem S cover),
    traceAt S e cover parity,shaAt S e cover parity⟩
end
end PhaseFourteen
