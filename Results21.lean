import Property21
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
open MasseyResearch PhaseSeventeen NumberField
namespace MasseyProducts
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => Multiplicative (ZMod p)

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => SeparableClosure K
local notation "Stage" => MasseyResearch.fieldStage K
variable (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

open GroundTheory.Global IsDedekindDomain PhaseSixteen
def fullFrob (p : ℕ) (S : Set (Places K)) : Prop :=
  ∀ E : Stage, IsPGroup p (E ≃ₐ[K] E) → ∀ x : E ≃ₐ[K] E,
    {v : Places K | v∈S ∧ atPrime E v ∧ IsConj (finiteProj E (frobAbs τ v)) x}.Infinite
theorem fullProperty {S : Set (Places K)} (h : fullFrob τ p S) : property13 τ p S := by
  intro E hr _ C hc
  haveI : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (hc.symm ▸ (Fact.out : p.Prime).one_lt)
  obtain ⟨u,hu⟩ := exists_ne (1 : C)
  have pg : IsPGroup p (E ≃ₐ[K] E) := fun x => ⟨1,by rw [pow_one,exponent hr]⟩
  apply (h E pg u.val).mono
  rintro v ⟨sv,unr,conj⟩
  have same : finiteProj E (frobAbs τ v)=u.val := by
    obtain ⟨j,hj⟩ := hr
    apply hj
    obtain ⟨z,hz⟩ := isConj_iff.mp conj
    have eq := congrArg j hz
    rw [map_mul,map_mul,map_inv,mul_comm (j z),mul_assoc,mul_inv_cancel,mul_one] at eq
    exact eq
  exact ⟨sv,unr,(congrArg Subgroup.zpowers same).trans (generates hr C hc u.property (fun e => hu (Subtype.ext e)))⟩

theorem corollary9_3 (roots : hasRoots K p) (S : Set (Places K)) (base : ↑(primesOverP K p) ⊆ S)
    (h : fullFrob τ p S) :
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  classical
  exact PhaseEighteen.theorem14 roots τ S base (tests τ (fullProperty τ h))

theorem propertyVanishing (roots : hasRoots K p) (S : Set (Places K)) (base : ↑(primesOverP K p) ⊆ S)
    (h : property13 τ p S) :
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  classical
  exact PhaseEighteen.theorem14 roots τ S base (tests τ h)

variable (L : PhaseSeventeen.fieldStage K) (dis : L.toIntermediateField ⊓ maximalPExtension K p = ⊥)
include dis in
theorem splitProperty : property13 τ p {v : Places K | SplitsCompletely L v} := by
  rintro E hr ⟨B,_,unr⟩ C hc
  apply fieldHit τ B _ E hr unr C hc
  constructor
  · intro a b ha hb
    obtain ⟨g,ua,ub⟩ := twoNonzero a b ha hb
    apply (splitSimultaneous L dis τ B a b g).mono
    rintro v ⟨hs,hv,h1,h2⟩
    exact ⟨hs,hv,h1.symm ▸ ua,h2.symm ▸ ub⟩
  · intro a b ha hb
    obtain ⟨g,ua,ub⟩ := kernelWitness a b ha hb
    apply (splitSimultaneous L dis τ B a b g).mono
    rintro v ⟨hs,hv,h1,h2⟩
    exact ⟨hs,hv,h1.trans ua,h2.symm ▸ ub⟩

include dis in
theorem splitConjunction :
    property13 τ p {v : Places K | SplitsCompletely L v} ∧
    {v : Places K | SplitsCompletely L v}.HasDirichletDensity (1/(Module.finrank K L:ℝ)) ∧
    (hasRoots K p → ∀ S : Set (Places K), ↑(primesOverP K p) ⊆ S →
    {v : Places K | SplitsCompletely L v} ⊆ S →
    ∀ n,3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ) := by
  classical
  exact ⟨splitProperty τ L dis,hasDirichletDensity_setOf_splitsCompletely K L,
    fun h S base contain => (PhaseEighteen.splittingVanishing L dis h S base contain).2⟩
end
end MasseyProducts
#check @MasseyProducts.fullFrob
#print axioms MasseyProducts.fullFrob
#check @MasseyProducts.fullProperty
#print axioms MasseyProducts.fullProperty
#check @MasseyProducts.corollary9_3
#print axioms MasseyProducts.corollary9_3
#check @MasseyProducts.propertyVanishing
#print axioms MasseyProducts.propertyVanishing
#check @MasseyProducts.splitProperty
#print axioms MasseyProducts.splitProperty
#check @MasseyProducts.splitConjunction
#print axioms MasseyProducts.splitConjunction
