import RootCoeff19
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

attribute [local instance 2000] Rep.hV2
attribute [local instance] PhaseEighteen.discSp PhaseEighteen.discT PhaseEighteen.actualAction PhaseEighteen.actualContinuous
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 310000
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] (e : placeEmbeddings K.1) (V : Finset (Places K.1))
  (cover : ∀ v : Places K.1, (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ V)
  (odd : Odd p)
local notation "Ω" => AlgebraicClosure ℚ
local notation "gc" => typedIso (K:=K) V
local notation "G" => galUnramifiedOutside K.1 Ω (↑V)
local notation "D" => gsRoots (K:=K) (↑V) p
local notation "Γ" => GalS K.1 (↑V)
local notation "φ" => gsFinFamily (F:=K.1) («Ω»:=Ω) (↑V) (fun v => finiteChoice (K:=K) e v.val)
local notation "Z" => zmodRep.{0} G p
local notation "M" => dualRep D Z
local notation "B" => dualRep D M
local notation "I₀" => gsLocalInvRootsQZ (K:=K) (↑V) (fun v => finiteChoice (K:=K) e v.val) p
local instance : IsDiscreteRep M := isDiscreteRep_dualRep D Z
local instance (v : ↥V) : IsDiscreteRep (Rep.res ((φ) v).toMonoidHom M) :=
  isDiscreteRep_res_dualRep_of_finite D Z ((φ) v)
include cover odd in
theorem realizeFinite [DecidableEq (Places K.1)] (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction Γ A] [ContinuousSMul Γ A] (u : A ≃+ M) (eu : ∀ (g : Γ) (x : A),u (g • x)=(M).ρ ((gc) g) (u x)) :
    finiteLift (p:=p) e V A := by
  have hd : Nonempty (D ≃+ ZMod p) := nonempty_addEquiv_gsRoots_of_mem (K:=K) (↑V) cover
  let _ : Finite D := finite_of_nonempty_addEquiv hd
  let _ : Finite M := finite_dualRep
  let _ : IsDiscreteRep B := isDiscreteRep_dualRep D M
  let _ (v : ↥V) : IsDiscreteRep (Rep.res ((φ) v).toMonoidHom B) :=
    isDiscreteRep_res_dualRep_of_finite D M ((φ) v)
  have core := mixedRootImage (K:=K) (↑V) (fun v => finiteChoice (K:=K) e v.val) cover odd
  let b := core.choose
  have hb := core.choose_spec.choose
  have perfect := core.choose_spec.choose_spec.1
  have image := core.choose_spec.choose_spec.2
  letI : TopologicalSpace M := PhaseEighteen.discSp M
  letI : DiscreteTopology M := PhaseEighteen.discT M
  letI : DistribMulAction G M := actualAction M
  letI : ContinuousSMul G M := actualContinuous M
  have act (g : G) (x : M) : g • x=(M).ρ g x := rfl
  have hc (g : G) (x : A) : u ((gc).symm g • x)=g • u x := by
    exact (eu _ x).trans (congrArg (fun y => (M).ρ y (u x)) ((gc).apply_symm_apply g))
  let F := coOne (gc).symm u hc
  let R := (compareOne M act).choose
  have m := moveLoc (finiteLoc e V) φ (gc).symm (fun v => (localIso (K:=K) V v).symm)
    (backwards e V) u hc
  have n := readLoc φ M act
  let a (v : ↥V) := (m v).choose.trans (n v).choose.symm
  let t (v : ↥V) := (charComparison (Rep.res ((φ) v).toMonoidHom B) b (fun g => hb ((φ) v g))).choose.symm
  let d (v : ↥V) := (changeChars (p:=p) (localIso (K:=K) V v)).toAddEquiv.trans (t v)
  let P (v : ↥V) := ptLocalPairing φ D M I₀ v (show 1+1=2 from rfl)
  refine ⟨fun v => (transportPerfect (a v) (d v) (P v) (perfect v) (killPrime (p:=p))).trans asLinear,?_⟩
  intro x ann
  have lifted := image (fun v => a v (x v)) (fun y => by
    refine Eq.trans ?_ (ann (pullChar (asMap (gc)) y))
    apply Finset.sum_congr rfl
    intro v _
    refine Eq.trans ?_ (transportedValue (a v) (d v) (P v) (perfect v) (killPrime (p:=p)) (x v)
      (charLoc (fun q => e (.inl q)) (↑V) v.val (pullChar (asMap (gc)) y))).symm
    exact congrArg (P v (a v (x v))) (congrArg (t v) (charSquare e V v y)))
  let z := lifted.choose
  have hz := lifted.choose_spec
  refine ⟨F.symm (R z),fun v => ?_⟩
  refine (m v).choose.injective (((m v).choose_spec _).symm.trans ?_)
  refine (congrArg (localRestrictionOne («M»:=M) ((φ) v)) (F.apply_symm_apply (R z))).trans ?_
  refine ((n v).choose_spec z).symm.trans ?_
  have hv : ptRes φ M v 1 z = a v (x v) := congrFun hz v
  exact (congrArg (n v).choose hv).trans ((n v).choose.apply_symm_apply _)
end
end PhaseNineteen

#check @PhaseNineteen.realizeFinite
#print axioms PhaseNineteen.realizeFinite
