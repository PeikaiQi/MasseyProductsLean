import Results21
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

theorem ranks (H : Type) [Group H] [Finite H] (hr : rankLE p H) :
    Nat.card H = 1 ∨ Nonempty (H ≃* P) ∨ Nonempty (H ≃* P × P) := by
  classical
  obtain ⟨j,hj⟩ := hr
  have card : Nat.card (P × P) = p^2 := by
    rw [Nat.card_prod,pow_two]
    have eq : Nat.card P=p := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
    rw [eq]
  have dv : Nat.card H ∣ p^2 := card ▸ Subgroup.card_dvd_of_injective j hj
  obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp dv
  interval_cases k
  · left;simpa using e
  · right;left
    rw [pow_one] at e
    have cy : IsCyclic H := isCyclic_of_prime_card (p:=p) e
    have t : Nonempty (H ≃* Multiplicative (ZMod (Nat.card H))) := ⟨(zmodCyclicMulEquiv cy).symm⟩
    rwa [e] at t
  · have h : j.range = ⊤ := by
      apply Subgroup.eq_of_le_of_card_ge le_top
      rw [Subgroup.card_top,← Nat.card_congr (MonoidHom.ofInjective hj).toEquiv,card,e]
    exact Or.inr (Or.inr ⟨MulEquiv.ofBijective j ⟨hj,MonoidHom.range_eq_top.mp h⟩⟩)
theorem binary {S : Set (Places K)} (base : (↑(primesOverP K 2) : Set _) ⊆ S) :
    property13 τ 2 S ↔ rankTwoConditions (p:=2) τ S := property13_iff τ base
end
end MasseyProducts
#check @MasseyProducts.ranks
#print axioms MasseyProducts.ranks
#check @MasseyProducts.binary
#print axioms MasseyProducts.binary
