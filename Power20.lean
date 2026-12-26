import Zero20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] {χ : Fin n → G → ZMod p}
    (D : DefiningSystem G (ZMod p) n χ) (S : PrefixInterval n)

theorem blockPower (g : G) (k : ℕ) (x : BlockSpace D S) (i : S.indices) (hi : n < i.val.val+k) :
    (g^(p^k) • x) i=x i := by
  induction k generalizing i x with
  | zero => omega
  | succ k ih =>
    let u := g^(p^k)
    have fix (y : BlockSpace D S) (hy : ∀ j : S.indices,i<j → y j=0) : (u • y) i=y i := by
      change ∑ j,blockMatrix D S u i j * y j=y i
      rw [Finset.sum_eq_single i, (blockUnitriangular D S u).2 i,one_mul]
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with h|h
        · rw [(blockUnitriangular D S u).1 h,zero_mul]
        · rw [hy _ h,mul_zero]
      · simp
    have step (m : ℕ) : (u^m • x) i=x i + m • ((u • x) i-x i) := by
      induction m with
      | zero => simp
      | succ m hm =>
        have hz := fix (u^m • x-x) (by
          intro j hj
          change (u^m • x) j-x j=0
          apply sub_eq_zero.mpr
          change i.val.val<j.val.val at hj
          clear hm
          induction m with
          | zero => simp
          | succ l hl => rw [pow_succ',mul_smul,show (u • (u^l • x)) j = _ from ih _ j (by omega),hl])
        rw [smul_sub] at hz
        change (u • (u^m • x)) i - (u • x) i = (u^m • x) i - x i at hz
        rw [pow_succ',mul_smul,sub_eq_iff_eq_add.mp hz,hm,succ_nsmul]
        abel
    rw [pow_succ,pow_mul]
    change (u^p • x) i = _
    rw [step p,nsmul_eq_mul,ZMod.natCast_self,zero_mul,add_zero]
end
end PhaseTwenty
#check @PhaseTwenty.blockPower
#print axioms PhaseTwenty.blockPower
