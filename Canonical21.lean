import Consequences21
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

open GroundTheory.LocalField
theorem canonicalClass (E : Stage) (v : Places K) (hv : atPrime E v)
    (i : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (g : AbsoluteGaloisGroup (v.adicCompletion K))
    (hg : degreeMap (v.adicCompletion K) g = Multiplicative.ofAdd 1) :
    IsConj (finiteProj E (frobAbs τ v)) (finiteProj E (absoluteGaloisGroupMap i g)) := by
  classical
  obtain ⟨B,_,u⟩ := finiteSupport ∅ E
  have hu : GroundTheory.ProfCoh.IsUnramifiedOutside (↑(B.erase v)) E.toIntermediateField := by
    intro y hy
    by_cases e : y=v
    · subst y;exact hv v (by simp)
    · exact u y fun z => hy (Finset.mem_erase.mpr ⟨e,z⟩)
  obtain ⟨a,ha⟩ := embeddingsDiffer (τ v) i
  have eq (x) : τ v (a x)=i x := DFunLike.congr_fun ha x
  have comp : absoluteGaloisGroupMap i g = a⁻¹ * absoluteGaloisGroupMap (τ v) g * a := by
    apply AlgEquiv.ext
    intro x
    apply a.injective
    change _ = a (a.symm (absoluteGaloisGroupMap (τ v) g (a x)))
    rw [AlgEquiv.apply_symm_apply]
    apply (τ v).injective
    change τ v (a (absoluteGaloisGroupMap i g x))=τ v (absoluteGaloisGroupMap (τ v) g (a x))
    rw [eq,absoluteGaloisGroupMap_commutes,absoluteGaloisGroupMap_commutes,eq]
  rw [comp,map_mul,map_mul,map_inv,localProjection τ E hu v (Finset.notMem_erase _ _) g hg]
  exact isConj_iff.mpr ⟨(finiteProj E a)⁻¹,by rw [inv_inv]⟩

theorem canonicalValue (E : Stage) (hr : rankLE p (E ≃ₐ[K] E)) (v : Places K) (hv : atPrime E v)
    (i : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (g : AbsoluteGaloisGroup (v.adicCompletion K))
    (hg : degreeMap (v.adicCompletion K) g = Multiplicative.ofAdd 1) :
    finiteProj E (frobAbs τ v) = finiteProj E (absoluteGaloisGroupMap i g) := by
  obtain ⟨j,hj⟩ := hr
  apply hj
  obtain ⟨z,hz⟩ := isConj_iff.mp (canonicalClass τ E v hv i g hg)
  have eq := congrArg j hz
  rw [map_mul,map_mul,map_inv,mul_comm (j z),mul_assoc,mul_inv_cancel,mul_one] at eq
  exact eq
end
end MasseyProducts
#check @MasseyProducts.canonicalClass
#print axioms MasseyProducts.canonicalClass
#check @MasseyProducts.canonicalValue
#print axioms MasseyProducts.canonicalValue
