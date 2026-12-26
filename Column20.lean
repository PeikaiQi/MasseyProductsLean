import System20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch PhaseSeventeen
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩

variable [DecidableEq (Places K)] (e : placeEmbeddings K)
theorem correctedStage (B T : Finset (Places K)) {n : ℕ} [NeZero n] (hn : 3≤n)
    (x : Fin n → globalChars p K (B∪T : Finset _))
    (D : DefiningSystem (GalS K (B∪T : Finset _)) (ZMod p) n (fun i => (x i).val))
    (vis : ∀ v∈T,pullChar (restrictedLoc K e (↑(B∪T)) (.inl v)) (x ⟨0,by omega⟩)≠0)
    (sur : Function.Surjective (oldRestriction (p:=p) e B T))
    (sep : ∀ y : shaTwo (selectedLoc e (↑(B∪T))) (BlockSpace D (prefixM n hn)),y.val=0) :
    MasseyContainsZero (fun i => (x i).val) := by
  obtain ⟨t,loc⟩ := allPlaceCorrection e B T hn x D allCup vis sur
  exact adjustedAdmissibleColumn (fun _ _ => rfl) (sequenceZM D hn).inclDistribMulActionHom D hn
    (prefixCoordinate D hn) (selectedLoc e (↑(B∪T))) (prefixAxis D hn) (lastCoordZero D hn)
    (prefixActionCoordinates D hn) ∅ (fun y => y=t)
    (fun _ => ⟨t,rfl,fun j => False.elim j.property⟩)
    (fun _ hj => False.elim hj) (fun j _ y eq => eq ▸ loc j)
    (fun z hz => sep ⟨_,AddSubgroup.mem_iInf.mpr hz⟩)
end
end PhaseTwenty
#check @PhaseTwenty.correctedStage
#print axioms PhaseTwenty.correctedStage
