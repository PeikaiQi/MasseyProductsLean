import CharGen18
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
attribute [local instance 2000] Rep.hV2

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
local notation "M" => zmodRep.{0} G p
local notation "B" => dualRep D M
local notation "I₀" => gsLocalInvRootsQZ S e p


local instance : IsDiscreteRep B := isDiscreteRep_dualRep D M
local instance (v : S) : IsDiscreteRep (Rep.res ((φ) v).toMonoidHom B) :=
  isDiscreteRep_res_dualRep_of_finite D M ((φ) v)
local notation "ψ" => gsRealFamily S r
local notation "J₀" => gsRealInvRootsQZ S r p
local instance (v : RealIndex K.1) : IsDiscreteRep (Rep.res ((ψ) v).toMonoidHom B) :=
  isDiscreteRep_res_dualRep_of_finite D M ((ψ) v)

include cover even in
theorem bothCharacters (h : hasRoots K.1 p) :
    ∃ (P : (v : S) → fibreChars p ((φ) v) ≃ₗ[ZMod p] Module.Dual (ZMod p) (fibreChars p ((φ) v)))
      (Q : (v : RealIndex K.1) → fibreChars p ((ψ) v) ≃ₗ[ZMod p] Module.Dual (ZMod p) (fibreChars p ((ψ) v))),
      ∀ (x : ∀ v, fibreChars p ((φ) v)) (w : ∀ v, fibreChars p ((ψ) v)),
        (∀ y : scalarChars p G, (∑ v, P v (x v) (pullChar ((φ) v) y)) +
          (∑ v, Q v (w v) (pullChar ((ψ) v) y)) = 0) →
          ∃ z : scalarChars p G, (∀ v, pullChar ((φ) v) z = x v) ∧ (∀ v, pullChar ((ψ) v) z = w v) := by
  exact charOrth φ ψ M B (AddEquiv.ulift : ULift.{0} (ZMod p) ≃+ ZMod p) (fun _ _ => rfl)
    (dualScalar S h) (dualFixed S h)
    (fun j => ptLocalPairing φ D M I₀ j (show 1+1=2 from rfl))
    (fun j => ptLocalPairing ψ D M J₀ j (show 1+1=2 from rfl))
    (finitePerfect S e cover M (nsmul_zmodRep_eq_zero _ p))
    (fun j => (realPerfect S r cover M (nsmul_zmodRep_eq_zero _ p) j).1)
    (fun X => (modifiedImage S r e cover even M (nsmul_zmodRep_eq_zero _ p) X).mp)
end
end PhaseEighteen
#check @PhaseEighteen.bothCharacters
#print axioms PhaseEighteen.bothCharacters
