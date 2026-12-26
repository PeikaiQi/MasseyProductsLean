import Final20
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
open MasseyResearch PhaseSeventeen NumberField
namespace MasseyProducts
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => Multiplicative (ZMod p)

variable {H : Type} [Group H]
/-- Elementary abelian of rank at most two, presented as a subgroup of the plane. -/
def rankLE (p : ℕ) (H : Type) [Group H] := ∃ j : H →* Multiplicative (ZMod p) × Multiplicative (ZMod p), Function.Injective j
theorem exponent (hr : rankLE p H) (g : H) : g^p=1 := by
  obtain ⟨j,hj⟩ := hr
  apply hj
  rw [map_pow,map_one]
  apply Prod.ext
  · change (j g).1^p=1
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul];rfl
  · change (j g).2^p=1
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul];rfl
theorem lineCard (hr : rankLE p H) {g : H} (hg : g≠1) : Nat.card (Subgroup.zpowers g)=p := by
  rw [Nat.card_zpowers]
  exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp (orderOf_dvd_of_pow_eq_one (exponent hr g))).resolve_left
    (fun e => hg (orderOf_eq_one_iff.mp e))
theorem generates (hr : rankLE p H) [Finite H] (C : Subgroup H) (hc : Nat.card C=p)
    {g : H} (hg : g∈C) (ne : g≠1) : Subgroup.zpowers g=C := by
  exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg) (by rw [hc,lineCard hr ne])
theorem coordinateLine {a b : H →* P}
    (sep : ∀ g h, a g=a h → b g=b h → g=h)
    (u : H) (nu : b u≠1) (v : H)
    (eq : (a v).toAdd * (b u).toAdd = (a u).toAdd * (b v).toAdd) :
    v∈Subgroup.zpowers u := by
  let c := (b v).toAdd / (b u).toAdd
  have nz : (b u).toAdd ≠ 0 := nu
  have pow (l : H →* P) : (l (u^c.val)).toAdd = c * (l u).toAdd := by
    rw [map_pow,toAdd_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]
  have same : v=u^c.val := by
    apply sep
    · apply Multiplicative.toAdd.injective
      rw [pow];unfold c;field_simp;linear_combination eq
    · apply Multiplicative.toAdd.injective
      rw [pow];exact (div_mul_cancel₀ _ nz).symm
  rw [same]
  exact Subgroup.npow_mem_zpowers _ _
end
end MasseyProducts
#check @MasseyProducts.rankLE
#print axioms MasseyProducts.rankLE
#check @MasseyProducts.exponent
#print axioms MasseyProducts.exponent
#check @MasseyProducts.lineCard
#print axioms MasseyProducts.lineCard
#check @MasseyProducts.generates
#print axioms MasseyProducts.generates
#check @MasseyProducts.coordinateLine
#print axioms MasseyProducts.coordinateLine
