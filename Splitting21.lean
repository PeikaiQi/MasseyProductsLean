import Hits21
import Projection21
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

open GroundTheory.Global PhaseTwenty PhaseSixteen
variable (L : PhaseSeventeen.fieldStage K) (dis : L.toIntermediateField ⊓ maximalPExtension K p = ⊥)
include dis in
theorem splitFull : fullFrob τ p {v : Places K | SplitsCompletely L v} := by
  classical
  intro E pg x fin
  have leP : E.toIntermediateField ≤ maximalPExtension K p :=
    le_iSup (fun F : {F : PhaseSeventeen.fieldStage K // IsPGroup p (F ≃ₐ[K] F)} => F.val.toIntermediateField) ⟨E,pg⟩
  have dis' : L.toIntermediateField ⊓ E.toIntermediateField=⊥ :=
    bot_unique ((inf_le_inf_left _ leP).trans dis.le)
  obtain ⟨M,hM,le,i,sub,hit⟩ := intermediateCyclic L E dis' x
  letI : NumberField M := NumberField.of_module_finite K M
  let j := fun w : Places M => choices M (.inl w)
  obtain ⟨B,_,u⟩ := finiteSupport ∅ E
  obtain ⟨C,_,t⟩ := finiteSupport ∅ L
  let d := GroundTheory.ProfCoh.underPlace (F:=K) (L:=M)
  have avoid := ((B.finite_toSet.union C.finite_toSet).union fin).biUnion (fun v _ => underFinite (L:=M) v)
  obtain ⟨w,⟨one,hx⟩,out⟩ := ((hitsInTower E x i sub hit j).sdiff avoid).nonempty
  let v := d w
  have bad : v∉ ((B : Set _) ∪ (C : Set _)) ∪
      {v : Places K | SplitsCompletely L v ∧ atPrime E v ∧ IsConj (finiteProj E (frobAbs τ v)) x} :=
    fun h => out (Set.mem_iUnion₂.mpr ⟨v,h,rfl⟩)
  have vb : v∉B := fun h => bad (Or.inl (Or.inl h))
  have vc : v∉C := fun h => bad (Or.inl (Or.inr h))
  apply bad
  refine Or.inr ⟨underSplit L le t w v one vc,?_,?_⟩
  · intro y hy
    have same : y=v := by simpa using hy
    exact u y (same.symm ▸ vb)
  obtain ⟨r,hr⟩ := towerDegree i w v one (τ v) (j w)
  obtain ⟨h,deg,eq⟩ := hr (frob (w.adicCompletion M))
  unfold frobAbs at hx
  rw [eq,map_mul,map_mul,map_inv,localProjection τ E u v vb h (deg (degreeFrob _))] at hx
  exact isConj_iff.mpr ⟨(finiteProj E r)⁻¹,by rw [inv_inv];exact hx⟩

include dis in
theorem proposition10_1 :
    fullFrob τ p {v : Places K | SplitsCompletely L v} ∧
    {v : Places K | SplitsCompletely L v}.HasDirichletDensity (1/(Module.finrank K L:ℝ)) ∧
    (hasRoots K p → ∀ S : Set (Places K), ↑(primesOverP K p) ⊆ S →
    {v : Places K | SplitsCompletely L v} ⊆ S →
    ∀ n,3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ) :=
  ⟨splitFull τ L dis,(splitConjunction τ L dis).2⟩
end
end MasseyProducts
#check @MasseyProducts.splitFull
#print axioms MasseyProducts.splitFull
#check @MasseyProducts.proposition10_1
#print axioms MasseyProducts.proposition10_1
