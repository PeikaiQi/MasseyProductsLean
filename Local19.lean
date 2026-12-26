import Compare19
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

set_option maxHeartbeats 1050000
section
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Finite H]
    {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] {p : ℕ}
theorem localTrivial (f : H →ₜ* G)
    (kill : ∀ x : A,p • x=0) (cop : p.Coprime (Nat.card H)) :
    Subsingleton (locCoh A f) := by
  letI := restrictAction A f
  letI : ContinuousSMul H A := ⟨(continuous_smul (M:=G) (X:=A)).comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have vanish (z : H1 H A) : z = 0 := by
    have a := natCard_nsmul_H1_eq_zero (G:=H) z
    have b := nsmul_H1_eq_zero (G:=H) (n:=p) kill z
    have eq := Nat.dvd_gcd ((addOrderOf_dvd_iff_nsmul_eq_zero).mpr b) ((addOrderOf_dvd_iff_nsmul_eq_zero).mpr a)
    rw [cop] at eq
    simpa only [Nat.dvd_one.mp eq,one_nsmul] using addOrderOf_nsmul_eq_zero z
  exact ⟨fun x y => (vanish x).trans (vanish y).symm⟩
end
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
  (e : placeEmbeddings K) (U : Finset (Places K)) (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction (GalS K U) A] [ContinuousSMul (GalS K U) A]
def finiteLift :=
  ∃ P : (v : ↥U) → mixedLocal e A U (.inl v.val) ≃+ Module.Dual (ZMod p) (newLocalChars (p:=p) v.val),
    ∀ x : ∀ v : ↥U, mixedLocal e A U (.inl v.val),
      (∀ y : globalChars p K (↑U), ∑ v, rationalInvariantMap (P v (x v)
        (charLoc (fun q => e (.inl q)) (↑U) v.val y)) = 0) →
        ∃ z : H1 (GalS K U) A, ∀ v : ↥U, localRestrictionOne (finiteLoc e U v) z = x v


def assemble {B : Finset (Places K)} (J : allPlaces K → Type)
    (u : ∀ v : ↥B,J (.inl v.val)) (w : ∀ v,J (.inr v)) :
    ∀ j : oldPlaceIndex B, J (actualPlace j)
  | .inl v => u v
  | .inr v => w v


end
end PhaseNineteen

#check @PhaseNineteen.localTrivial
#print axioms PhaseNineteen.localTrivial
#check @PhaseNineteen.finiteLift
#print axioms PhaseNineteen.finiteLift
#check @PhaseNineteen.assemble
#print axioms PhaseNineteen.assemble
