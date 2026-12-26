import Quantitative17

/- Type contracts for the principal assertions. No proof placeholders. -/
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
open MasseyResearch NumberField PhaseSixteen
namespace Challenge

def Vanishes (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ n, 3 ≤ n → ∀ χ : Fin n → G → ZMod p,
    Nonempty (DefiningSystem G (ZMod p) n χ) →
    ∃ D : DefiningSystem G (ZMod p) n χ, ∃ f : G → ZMod p, Continuous f ∧
      ∀ g h : G, D.value (g, h) = f h - f (g * h) + f g

def Absolute : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    Vanishes p (AbsoluteGaloisGroup K)

variable (K : Type) [Field K] [NumberField K] [DecidableEq (Places K)]
    (p : ℕ) [Fact p.Prime]

def Restricted : Prop :=
  hasRoots K p → ∀ τ, ∀ S : Set (Places K), ↑(primesOverP K p) ⊆ S →
    rankTwoConditions (p:=p) τ S → Vanishes p (GalS K S)

def Uniform : Prop :=
  hasRoots K p → ∀ B : Finset (Places K), primesOverP K p ⊆ B →
    uniformConclusion (p:=p) B Set.univ ∧ boundedCommon p B Set.univ

def Quantitative : Prop :=
  hasRoots K p → ∀ τ, ∀ S : Set (Places K), ↑(primesOverP K p) ⊆ S →
    rankTwoConditions (p:=p) τ S → ∀ B : Finset (Places K), primesOverP K p ⊆ B → ↑B ⊆ S →
    uniformConclusion (p:=p) B S ∧ fixedBound p B S ∧ boundedCommon p B S
end Challenge
#check @Challenge.Absolute
#print axioms Challenge.Absolute
#check @Challenge.Restricted
#print axioms Challenge.Restricted
#check @Challenge.Uniform
#print axioms Challenge.Uniform
#check @Challenge.Quantitative
#print axioms Challenge.Quantitative
