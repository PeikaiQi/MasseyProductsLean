import EvenPair18
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
attribute [local instance 2000] Rep.hV2
attribute [local instance] PhaseThirteen.rootsAction
section
local notation "Ω" => AlgebraicClosure ℚ
variable {K : FiniteSubfield} (S : Set (HeightOneSpectrum (𝓞 K.1))) [Fintype S]
  (e : ∀ v : S, Ω →ₐ[K.1] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 K.1)).adicCompletion K.1))
  {p : ℕ} [Fact p.Prime] (cover : ∀ v : HeightOneSpectrum (𝓞 K.1), (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ S)
  (r : ∀ w : RealIndex K.1, Ω →ₐ[K.1] AlgebraicClosure w.val.Completion) (even : Even p)
local notation "φ" => gsFinFamily S e
local notation "D" => gsRoots S p
set_option quotPrecheck false
local notation "G" => galUnramifiedOutside K.1 Ω S
local notation "L" => GroundTheory.ProfCoh.maxUnramifiedOutside K.1 Ω S
local notation "ψ" => gsRealFamily S r

include cover even in
theorem actualEven :
    evenData φ ψ (bundled G (rootModule p L)) p := by
  change evenData φ ψ D p
  refine ⟨isDiscreteRep_gsRoots S p,finite_of_nonempty_addEquiv (nonempty_addEquiv_gsRoots_of_mem S cover),
    gsTrace S r e p,?_⟩
  intro A hd hf ha
  exact (PhaseTwelve.evenSha S r e cover even A ha).2
end
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime]
  (e : placeEmbeddings K.1) (V : Finset (Places K.1))
  (even : Even p)
  (cover : ∀ v : Places K.1, (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ V)
local notation "OmegaQ" => AlgebraicClosure ℚ
local notation "C" => IsAlgClosure.equiv K.1 (SeparableClosure K.1) OmegaQ
local notation "gc" => autChange (stageIso (↑V : Set (Places K.1)) C)
local notation "lc" => fun v : ↥V => autChange (localCongr (K:=K) v.val)
local notation "φ" => gsFinFamily (↑V) (fun v => finiteChoice e v.val)
local notation "ψ" => gsRealFamily (K:=K) (↑V) (realChoice (K:=K) e)
include even cover in
theorem evenPrefix (h : hasRoots K.1 p) {n : ℕ} (hn : 3 ≤ n)
    {χ : Fin n → GalS K.1 (↑V) → ZMod p}
    (D : DefiningSystem (GalS K.1 (↑V)) (ZMod p) n χ) :
    prefixGlobalPairing e (↑V) D hn := by
  refine @evenPaired p _ K.1 _ _ e V
    K.1 (GroundTheory.ProfCoh.maxUnramifiedOutside K.1 OmegaQ (↑V)) _ _
    (GroundTheory.ProfCoh.maxUnramifiedOutside K.1 OmegaQ (↑V)).algebra
    (isGalois_maxUnramifiedOutside (F := K.1) (Ω := AlgebraicClosure ℚ) (↑V))
    (fun v : ↥V => Gal(AlgebraicClosure (v.val.adicCompletion K.1)/v.val.adicCompletion K.1))
    _ _ _ _ (φ) (gc).symm
    (fun w : RealIndex K.1 => Gal(AlgebraicClosure w.val.Completion/w.val.Completion))
    _ _ _ _ (fun v => fintype_gal_infAlgClosure (K:=K) v.val) _ (ψ) (fun w => (archIso (K:=K) w).symm) (fun v σ => archBack (K:=K) e V v σ) (fun v => (localIso (K:=K) V v).symm) ?_ h ?_ n hn χ D
  · intro v σ
    exact backwards e V v σ
  · exact actualEven (K:=K) (↑V) (fun v => finiteChoice e v.val) cover (realChoice (K:=K) e) even


end
end PhaseEighteen
#check @PhaseEighteen.actualEven
#print axioms PhaseEighteen.actualEven
#check @PhaseEighteen.evenPrefix
#print axioms PhaseEighteen.evenPrefix
