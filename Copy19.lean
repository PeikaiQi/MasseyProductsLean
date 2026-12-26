import Roots19
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

open PhaseSeventeen
set_option maxHeartbeats 1800000

def absoluteClaim (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ n, 3≤n → ∀ χ : Fin n → AbsoluteGaloisGroup K → ZMod p, MasseyDefined χ → MasseyContainsZero χ

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {p : ℕ} [Fact p.Prime]

theorem pullClaim (u : AbsoluteGaloisGroup K ≃ₜ* AbsoluteGaloisGroup L)
    (ok : absoluteClaim L p) : absoluteClaim K p := by
  intro n hn χ defn
  haveI : NeZero n := ⟨by omega⟩
  let xs (i : Fin n) : scalarChars p (AbsoluteGaloisGroup K) :=
    ⟨χ i,defn.some.continuous_adjacent i,defn.some.adjacent_mul (by omega) i⟩
  let ys := fun i => changeChars u (xs i)
  have good := ok n hn (fun i => (ys i).val) ⟨restrictSystem xs defn.some (asMap u.symm)⟩
  have hz := PhaseSixteen.pullZero17 (by omega) ys (asMap u) good
  have back : (fun i g => (ys i).val (asMap u g)) = χ := by
    funext i g
    change χ i (u.symm (u g)) = χ i g
    rw [u.symm_apply_apply]
  rw [back] at hz
  exact hz

theorem claimIff (i : K ≃+* L) : absoluteClaim K p ↔ absoluteClaim L p :=
  ⟨pullClaim (absChange i).symm, pullClaim (absChange i)⟩

theorem noRootsModel (no : ¬hasRoots K p) :
    ∃ F : FiniteSubfield, Nonempty (K ≃+* F.1) ∧ ¬hasRoots F.1 p ∧
      (absoluteClaim K p ↔ absoluteClaim F.1 p) ∧
      ∀ [DecidableEq (Places F.1)] (e : placeEmbeddings F.1),
        twistedStages (p:=p) e ∧ rootPoitouTate (p:=p) e := by
  have odd : Odd p := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h|h
    · subst p
      exact False.elim (no ⟨-1,IsPrimitiveRoot.neg_one 0 (by decide)⟩)
    · exact Nat.odd_iff.mpr h
  obtain ⟨F,⟨i⟩⟩ := historicalCopy K
  refine ⟨F,⟨i⟩,?_,claimIff i,?_⟩
  · rintro ⟨ζ,h⟩
    exact no ⟨i.symm ζ,h.map_of_injective i.symm.injective⟩
  · intro _ e
    exact ⟨twistedStagesAt e odd,rootPoitouTateAt e odd⟩
end
end PhaseNineteen
#check @PhaseNineteen.absoluteClaim
#print axioms PhaseNineteen.absoluteClaim
#check @PhaseNineteen.pullClaim
#print axioms PhaseNineteen.pullClaim
#check @PhaseNineteen.claimIff
#print axioms PhaseNineteen.claimIff
#check @PhaseNineteen.noRootsModel
#print axioms PhaseNineteen.noRootsModel
