import Interface18
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
open TauCeti.RestrictedRamification PhaseSixteen PhaseSeventeen

attribute [local instance 2000] Rep.hV2
attribute [local instance] PhaseThirteen.bundledDiscrete
section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (A : Rep.{0} (ULift.{0} ℤ) H) [IsDiscreteRep A]
local instance discSp : TopologicalSpace A := ⊥
local instance discT : DiscreteTopology A := ⟨rfl⟩
def actualAction : DistribMulAction H A where
  smul g x := A.ρ g x
  one_smul x := by change A.ρ 1 x = x; rw [map_one];rfl
  mul_smul g h x := by change A.ρ (g*h) x = A.ρ g (A.ρ h x);rw [map_mul];rfl
  smul_add g := map_add (A.ρ g)
  smul_zero g := map_zero (A.ρ g)

attribute [local instance] actualAction
theorem actualContinuous : ContinuousSMul H A :=
  continuousSMul_iff_stabilizer_isOpen.mpr (fun x => IsDiscreteRep.isOpen_stabilizer (A:=A) x)
end

attribute [local instance] discSp discT actualAction actualContinuous
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime]
  (e : placeEmbeddings K.1) (V : Finset (Places K.1))
  (odd : Odd p)
  (cover : ∀ v : Places K.1, (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ V)


local notation "OmegaQ" => AlgebraicClosure ℚ
local notation "C" => IsAlgClosure.equiv K.1 (SeparableClosure K.1) OmegaQ
local notation "gc" => autChange (stageIso (↑V : Set (Places K.1)) C)
local notation "lc" => fun v : ↥V => autChange (localCongr (K:=K) v.val)
local notation "φ" => gsFinFamily (F:=K.1) (Ω:=OmegaQ) (↑V) (fun v => finiteChoice (K:=K) e v.val)


local notation "G" => galUnramifiedOutside K.1 OmegaQ (↑V)
local notation "D" => gsRoots (K:=K) (↑V) p
local notation "Γ" => GalS K.1 (↑V)
abbrev selectedTwist (R : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep R] :=
  letI : DistribMulAction G R := actualAction R
  letI : ContinuousSMul G R := actualContinuous R
  let a : Γ ≃ₜ* G := (gc)
  letI := restrictAction R a.toContinuousMonoidHom
  letI : ContinuousSMul Γ R := changedContinuous (M:=R) a
  shaOne (selectedLoc e (↑V)) R

include odd in
def twistedOne (R : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep R] (kill : ∀ y : R,p • y=0) :
    selectedTwist e V R ≃+ ptSha φ R 1 := by
  letI : DistribMulAction G R := actualAction R
  letI : ContinuousSMul G R := actualContinuous R
  let a : Γ ≃ₜ* G := (gc)
  letI := restrictAction R a.toContinuousMonoidHom
  letI : ContinuousSMul Γ R := changedContinuous (M:=R) a
  have hc (g : G) (x : R) : (AddEquiv.refl R) ((gc).symm g • x) = g • (AddEquiv.refl R) x := by
    change a (a.symm g) • x = g • x
    rw [ContinuousMulEquiv.apply_symm_apply]
  exact ((idOnKernel (archShaOne e V R (ordinaryArch (K:=K) (Or.inl odd)) kill)).trans
    (moveOne (finiteLoc e V) φ (gc).symm (fun v => (localIso (K:=K) V v).symm)
      (backwards e V) (AddEquiv.refl R) hc)).trans (shaOneIso φ R (fun _ _ => rfl)).symm

include odd cover in
theorem selectedTwistedPairing (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [Finite M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] (kill : ∀ x : M,p • x=0) :
    let _ : DistribMulAction G M := restrictAction M (gc).symm.toContinuousMonoidHom
    let _ : ContinuousSMul G M := changedContinuous (M:=M) (gc).symm
    let _ : Finite (bundled G M) := inferInstanceAs (Finite M)
    let _ : IsDiscreteRep (dualRep D (bundled G M)) := isDiscreteRep_dualRep D (bundled G M)
    Nonempty (shaTwo (selectedLoc e (↑V)) M ≃+ (selectedTwist e V (dualRep D (bundled G M)) →+ ZMod p)) := by
  let _ : DistribMulAction G M := restrictAction M (gc).symm.toContinuousMonoidHom
  let _ : ContinuousSMul G M := changedContinuous (M:=M) (gc).symm
  let _ : Finite (bundled G M) := inferInstanceAs (Finite M)
  let _ : IsDiscreteRep (dualRep D (bundled G M)) := isDiscreteRep_dualRep D (bundled G M)
  have h := PhaseEighteen.twistedAt (p:=p) e V odd cover M kill
  let i := twistedOne (p:=p) e V odd (dualRep D (bundled G M))
    (nsmul_dualRep_eq_zero_of_nsmul (M:=bundled G M) (fun x => kill x))
  exact ⟨(Classical.choice h).trans (changeFunctional i.symm p)⟩

end
end PhaseEighteen

#check @PhaseEighteen.actualAction
#print axioms PhaseEighteen.actualAction
#check @PhaseEighteen.actualContinuous
#print axioms PhaseEighteen.actualContinuous
#check @PhaseEighteen.selectedTwist
#print axioms PhaseEighteen.selectedTwist
#check @PhaseEighteen.twistedOne
#print axioms PhaseEighteen.twistedOne
#check @PhaseEighteen.selectedTwistedPairing
#print axioms PhaseEighteen.selectedTwistedPairing
