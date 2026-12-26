import Cokernel17
import Real15
import RealPerfect
import ArithmeticImages
import ArithmeticAdjoints
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
open TauCeti.RestrictedRamification
abbrev RealIndex (K : Type) [Field K] [NumberField K] := {v : InfinitePlace K // v.IsReal}
local instance galInf {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) : IsGalois v.Completion (AlgebraicClosure v.Completion) :=
  by
  letI : CharZero v.Completion := ⟨fun m n h => by
    apply (Nat.cast_injective (R:=F))
    apply (algebraMap F v.Completion).injective
    rw [map_natCast,map_natCast];exact h⟩
  exact IsGalois.of_algEquiv (IsAlgClosure.equiv v.Completion (SeparableClosure v.Completion) (AlgebraicClosure v.Completion))
section
variable {K Y : Type} [Field K] [NumberField K] [Field Y] [Algebra K Y] [IsGalois K Y]
 (U : Set (Places K))
theorem archSquare (c : SeparableClosure K ≃ₐ[K] Y) (v : InfinitePlace K)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.Completion))
    (d : SeparableClosure (v.Completion) ≃ₐ[v.Completion] AlgebraicClosure (v.Completion))
    (σ : AbsoluteGaloisGroup (v.Completion)) :
    autChange (stageIso U c) (((restrictionS K (SeparableClosure K) U).comp (absoluteGaloisGroupMap τ)) σ) =
      GroundTheory.ProfCoh.decompHomS (v.Completion) U
      (((d.restrictScalars K).toAlgHom.comp τ).comp c.symm.toAlgHom) (autChange d σ) := by
  let ι := ((d.restrictScalars K).toAlgHom.comp τ).comp c.symm.toAlgHom
  let j := ι.comp (GroundTheory.ProfCoh.maxUnramifiedOutside K Y U).val
  apply AlgEquiv.ext
  intro y
  apply j.injective
  refine Eq.trans ?_ (GroundTheory.ProfCoh.decompHom_apply j (d.autCongr σ) y).symm
  let a := (stageIso U c).symm y
  change d (τ (c.symm (c ((((restrictionS K (SeparableClosure K) U).comp (absoluteGaloisGroupMap τ)) σ a :
    TauCeti.RestrictedRamification.maxUnramifiedOutside K (SeparableClosure K) U) : SeparableClosure K)))) =
    d (σ (d.symm (d (τ a))))
  rw [c.symm_apply_apply,d.symm_apply_apply]
  apply congrArg d
  exact (congrArg τ ((absoluteGaloisGroupMap τ σ).restrictNormal_commutes
    (TauCeti.RestrictedRamification.maxUnramifiedOutside K (SeparableClosure K) U) a)).trans
      (absoluteGaloisGroupMap_commutes τ σ a)
end
section
variable {K : Type} [Field K] [NumberField K] (e : placeEmbeddings K) (V : Finset (Places K))
abbrev realLoc (v : RealIndex K) :=
  selectedLoc e (↑V) (⟨.inr v.val,trivial⟩ : ramifiedAndInfinite (K:=K) (↑V))

theorem separateArch {T : Type} [CompleteLattice T] (a : ramifiedAndInfinite (K:=K) (↑V) → T)
    (ha : ∀ v : InfinitePlace K,v.IsComplex → a ⟨.inr v,trivial⟩ = ⊤) :
    (⨅ j, a j) = (⨅ v : ↥V, a ⟨.inl v.val,v.property⟩) ⊓ (⨅ v : RealIndex K,a ⟨.inr v.val,trivial⟩) := by
  apply le_antisymm (le_inf (le_iInf fun v => iInf_le a _) (le_iInf fun v => iInf_le a _))
  apply le_iInf
  rintro ⟨v,hv⟩
  cases v with
  | inl v => exact inf_le_left.trans (iInf_le (fun w : ↥V => a ⟨.inl w.val,w.property⟩) ⟨v,hv⟩)
  | inr v =>
    rcases v.isReal_or_isComplex with hr|hc
    · exact inf_le_right.trans (iInf_le (fun w : RealIndex K => a ⟨.inr w.val,trivial⟩) ⟨v,hr⟩)
    · rw [ha v hc];exact le_top

variable {p : ℕ} [Fact p.Prime] (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (GalS K V) M] [ContinuousSMul (GalS K V) M]
theorem keepOne (kill : ∀ x : M,p • x=0) :
    shaOne (selectedLoc e (↑V)) M = shaOne (finiteLoc e V) M ⊓ shaOne (realLoc e V) M := by
  refine separateArch V (fun j => (localRestrictionOne (M:=M) (selectedLoc e (↑V) j)).ker) ?_
  intro v hc
  haveI : Subsingleton (AbsoluteGaloisGroup (placeField K (Sum.inr v))) := complexPlaceTrivial v hc
  exact vanishOne (G:=GalS K V) (selectedLoc e (↑V) ⟨.inr v,trivial⟩) kill
    (by rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩];simp)
theorem keepTwo (kill : ∀ x : M,p • x=0) :
    shaTwo (selectedLoc e (↑V)) M = shaTwo (finiteLoc e V) M ⊓ shaTwo (realLoc e V) M := by
  refine separateArch V (fun j => (localRestrictionTwo (M:=M) (selectedLoc e (↑V) j)).ker) ?_
  intro v hc
  haveI : Subsingleton (AbsoluteGaloisGroup (placeField K (Sum.inr v))) := complexPlaceTrivial v hc
  exact vanishTwo (G:=GalS K V) (selectedLoc e (↑V) ⟨.inr v,trivial⟩) kill
    (by rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩];simp)
end
variable {K : FiniteSubfield} (e : placeEmbeddings K.1) (V : Finset (Places K.1))
local notation "Ω" => AlgebraicClosure ℚ
local notation "C" => IsAlgClosure.equiv K.1 (SeparableClosure K.1) Ω
local notation "gc" => autChange (stageIso (↑V : Set (Places K.1)) C)
def realCongr (v : InfinitePlace K.1) :=
  IsAlgClosure.equiv v.Completion (SeparableClosure v.Completion) (AlgebraicClosure v.Completion)
def realChoice (v : RealIndex K.1) : Ω →ₐ[K.1] AlgebraicClosure v.val.Completion :=
  (((realCongr (K:=K) v.val).restrictScalars K.1).toAlgHom.comp (e (.inr v.val))).comp (C).symm.toAlgHom
local notation "ψ" => gsRealFamily (↑V) (realChoice e)
abbrev archIso (v : RealIndex K.1) :
    AbsoluteGaloisGroup v.val.Completion ≃ₜ* Gal(AlgebraicClosure v.val.Completion/v.val.Completion) :=
  autChange (realCongr (K:=K) v.val)

theorem archForward (v : RealIndex K.1) (σ : AbsoluteGaloisGroup v.val.Completion) :
    (gc) (realLoc e V v σ) = (ψ) v (archIso (K:=K) v σ) :=
  archSquare (K:=K.1) (Y:=Ω) (↑V) C v.val (e (.inr v.val)) (realCongr (K:=K) v.val) σ

theorem archBack (v : RealIndex K.1) (σ : Gal(AlgebraicClosure v.val.Completion/v.val.Completion)) :
    (gc).symm ((ψ) v σ) = realLoc e V v ((archIso (K:=K) v).symm σ) :=
  by
    let a := (gc)
    let b := archIso (K:=K) v
    have h := archForward e V v (b.symm σ)
    have k := congrArg ((ψ) v) (b.apply_symm_apply σ)
    exact (a.symm_apply_eq).mpr (h.trans k).symm
end
end PhaseEighteen
#check @PhaseEighteen.archSquare
#print axioms PhaseEighteen.archSquare
#check @PhaseEighteen.separateArch
#print axioms PhaseEighteen.separateArch
#check @PhaseEighteen.keepOne
#print axioms PhaseEighteen.keepOne
#check @PhaseEighteen.keepTwo
#print axioms PhaseEighteen.keepTwo
#check @PhaseEighteen.archForward
#print axioms PhaseEighteen.archForward
#check @PhaseEighteen.archBack
#print axioms PhaseEighteen.archBack
