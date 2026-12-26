import Fixed21
import Cyclic21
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

open GroundTheory.Global
theorem hitsInTower (E : Stage) (x : E ≃ₐ[K] E)
    {M : IntermediateField K Ω} [NumberField M]
    (i : SeparableClosure K →ₐ[K] SeparableClosure M)
    (sub : ∀ g, finiteProj E (absoluteGaloisGroupMap i g)∈Subgroup.zpowers x)
    (hit : ∃ g, finiteProj E (absoluteGaloisGroupMap i g)=x)
    (j : ∀ w : Places M, SeparableClosure M →ₐ[M] SeparableClosure (w.adicCompletion M)) :
    {w : Places M | w∈degreeOnePrimes K M ∧ finiteProj E (absoluteGaloisGroupMap i (frobAbs j w))=x}.Infinite := by
  let H := Subgroup.zpowers x
  let y := (finiteProj E).comp (absoluteGaloisGroupMap i)
  let h : AbsoluteGaloisGroup M →ₜ* H :=
    ⟨y.toMonoidHom.codRestrict H sub,y.continuous.subtype_mk sub⟩
  let e := (zmodCyclicMulEquiv (G:=H) inferInstance).symm
  let u : H →ₜ* Multiplicative (ZMod (Nat.card H)) := ⟨e.toMonoidHom,continuous_of_discreteTopology⟩
  haveI : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨g,hg⟩ := hit
  apply (cyclicHits (F:=K) j (u.comp h) g).mono
  rintro w ⟨one,eq⟩
  exact ⟨one,(congrArg Subtype.val (e.injective (show e (h (frobAbs j w))=e (h g) from eq))).trans hg⟩
end
end MasseyProducts
#check @MasseyProducts.hitsInTower
#print axioms MasseyProducts.hitsInTower
