import Pair15
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen NumberField IsDedekindDomain
namespace PhaseFifteen
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime]
  (e : placeEmbeddings K.1) (V : Finset (Places K.1))
  (parity : Odd p ∨ IsTotallyComplex K.1)
  (cover : ∀ v : Places K.1, (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ V)

theorem ordinaryArch (par : Odd p ∨ IsTotallyComplex K.1) : archCoprime K.1 p := by
  rcases par with o|c
  · left; intro eq; rw [eq] at o; exact (by decide : ¬Odd 2) o
  · exact .inr c.isComplex

local notation "OmegaQ" => AlgebraicClosure ℚ
local notation "C" => IsAlgClosure.equiv K.1 (SeparableClosure K.1) OmegaQ
local notation "gc" => autChange (stageIso (↑V : Set (Places K.1)) C)
local notation "lc" => fun v : ↥V => autChange (localCongr (K:=K) v.val)
local notation "φ" => gsFinFamily (↑V) (fun v => finiteChoice e v.val)

theorem reverseSquare {X Y A B : Type} [Group X] [Group Y] [Group A] [Group B]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B]
    (i : X ≃ₜ* Y) (j : A ≃ₜ* B) (r : A →ₜ* X) (s : B →ₜ* Y)
    (sq : ∀ x, i (r x) = s (j x)) (g : B) : i.symm (s g) = r (j.symm g) := by
  apply i.injective
  rw [i.apply_symm_apply,sq,j.apply_symm_apply]

theorem familyBack {F Y : Type} [Field F] [NumberField F] [Field Y] [Algebra F Y] [IsGalois F Y]
    (S : Set (Places F)) (c : SeparableClosure F ≃ₐ[F] Y)
    (t : ∀ v : S, SeparableClosure F →ₐ[F] SeparableClosure (v.val.adicCompletion F))
    (d : ∀ v : S, SeparableClosure (v.val.adicCompletion F) ≃ₐ[v.val.adicCompletion F]
      AlgebraicClosure (v.val.adicCompletion F))
    (v : S) (σ : Gal(AlgebraicClosure (v.val.adicCompletion F)/v.val.adicCompletion F)) :
    (autChange (stageIso S c)).symm
      (gsFinFamily S (fun w => (((d w).restrictScalars F).toAlgHom.comp (t w)).comp c.symm.toAlgHom) v σ) =
    TauCeti.RestrictedRamification.localToGaloisGroupS F S v.val (t v) ((autChange (d v)).symm σ) :=
  reverseSquare (autChange (stageIso S c)) (autChange (d v))
    (TauCeti.RestrictedRamification.localToGaloisGroupS F S v.val (t v))
    (gsFinFamily S (fun w => (((d w).restrictScalars F).toAlgHom.comp (t w)).comp c.symm.toAlgHom) v)
    (exactFamily S c t d v) σ

abbrev localIso (v : ↥V) :
    AbsoluteGaloisGroup (placeField K.1 (.inl v.val)) ≃ₜ*
      Gal(AlgebraicClosure (v.val.adicCompletion K.1)/v.val.adicCompletion K.1) :=
  (lc) v

theorem backwards (v : ↥V)
    (g : Gal(AlgebraicClosure (v.val.adicCompletion K.1)/v.val.adicCompletion K.1)) :
    (gc).symm ((φ) v g) = finiteLoc e V v ((localIso (K:=K) V v).symm g) := by
  exact familyBack (F:=K.1) (Y:=OmegaQ) (↑V) C (fun w => e (.inl w.val))
    (fun w => localCongr (K:=K) w.val) v g

include parity cover in
theorem prefixAt (h : hasRoots K.1 p) {n : ℕ} (hn : 3 ≤ n)
    {χ : Fin n → GalS K.1 (↑V) → ZMod p}
    (D : DefiningSystem (GalS K.1 (↑V)) (ZMod p) n χ) :
    prefixGlobalPairing e (↑V) D hn := by
  refine @pairedAt p _ K.1 _ _ e V (ordinaryArch (K:=K) parity)
    K.1 (GroundTheory.ProfCoh.maxUnramifiedOutside K.1 OmegaQ (↑V)) _ _
    (GroundTheory.ProfCoh.maxUnramifiedOutside K.1 OmegaQ (↑V)).algebra
    (isGalois_maxUnramifiedOutside (F := K.1) (Ω := AlgebraicClosure ℚ) (↑V))
    (fun v : ↥V => Gal(AlgebraicClosure (v.val.adicCompletion K.1)/v.val.adicCompletion K.1))
    _ _ _ _ (φ) (gc).symm (fun v => (localIso (K:=K) V v).symm) ?_ h ?_ n hn χ D
  · intro v σ
    exact backwards e V v σ
  · exact bundledSha (K:=K) (↑V) (fun v => finiteChoice e v.val) cover parity

variable [DecidableEq (Places K.1)]
include parity in
theorem ordinaryStages : hasRoots K.1 p → reducedStages (p:=p) e := by
  intro h
  constructor
  · intro B A cov dis
    exact finiteOrthogonalityAt e B A dis parity h
      (fun v hv => cov ((mem_primesOverP K.1 p v).mpr hv))
  · intro W cov n hn χ D
    exact prefixAt e W parity (fun v hv => cov ((mem_primesOverP K.1 p v).mpr hv)) h hn D
end
end PhaseFifteen
#check @PhaseFifteen.ordinaryArch
#print axioms PhaseFifteen.ordinaryArch
#check @PhaseFifteen.backwards
#print axioms PhaseFifteen.backwards
#check @PhaseFifteen.prefixAt
#print axioms PhaseFifteen.prefixAt
#check @PhaseFifteen.ordinaryStages
#print axioms PhaseFifteen.ordinaryStages
#check @PhaseFifteen.reverseSquare
#print axioms PhaseFifteen.reverseSquare
#check @PhaseFifteen.localIso
#print axioms PhaseFifteen.localIso
#check @PhaseFifteen.familyBack
#print axioms PhaseFifteen.familyBack
