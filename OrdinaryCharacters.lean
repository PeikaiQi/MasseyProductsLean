import Characters14
open GroundTheory.ProfCoh GroundTheory.Global IsDedekindDomain NumberField CategoryTheory
open PhaseThirteen MasseyResearch
namespace PhaseFourteen
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance 2000] Rep.hV2
section
variable {p : ℕ} [Fact p.Prime] {X A B : Type}
    [AddCommGroup X] [AddCommGroup A] [AddCommGroup B] [Module (ZMod p) X]

theorem localLinear (a : A ≃+ X) (b : B ≃+ X)
    (P : A →+ B →+ QZ) (hp : Function.Bijective P) :
    ∃ E : X ≃ₗ[ZMod p] Module.Dual (ZMod p) X,
      ∀ x y, zmodToQZ p (E x y) = P (a.symm x) (b.symm y) := by
  have kill (x : X) : p • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,zero_smul]
  let T : (X →+ ZMod p) ≃+ (X →+ QZ) :=
    AddEquiv.ofBijective (AddMonoidHom.compHom (zmodToQZ p)) (by
      refine ⟨comp_zmodToQZ_injective,fun f => ?_⟩
      have k : ∀ x, p • f x = 0 := fun x => by rw [← map_nsmul, kill, map_zero]
      exact ⟨zmodOfQZ f k, AddMonoidHom.ext (zmodToQZ_zmodOfQZ f k)⟩)
  let R : (B →+ QZ) ≃+ (X →+ QZ) :=
    { toFun := fun f => f.comp b.symm.toAddMonoidHom
      invFun := fun f => f.comp b.toAddMonoidHom
      left_inv := by intro f;ext y;simp
      right_inv := by intro f;ext y;simp
      map_add' := fun _ _ => rfl }
  let e := ((a.symm.trans (AddEquiv.ofBijective P hp)).trans R).trans T.symm
  let f : X →ₗ[ZMod p] Module.Dual (ZMod p) X :=
    { toFun := fun x => AddMonoidHom.toZModLinearMap p (e x)
      map_add' := by intro x y; ext z; exact DFunLike.congr_fun (e.map_add x y) z
      map_smul' := by intro r x; ext z; exact DFunLike.congr_fun (ZMod.map_smul e r x) z }
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => e.injective (AddMonoidHom.ext fun z => DFunLike.congr_fun h z),?_⟩
    intro g
    obtain ⟨x,h⟩ := e.surjective g.toAddMonoidHom
    exact ⟨x,LinearMap.ext fun z => DFunLike.congr_fun h z⟩
  exact ⟨LinearEquiv.ofBijective f hf,fun x y =>
    DFunLike.congr_fun (T.apply_symm_apply (R (P (a.symm x)))) y⟩

theorem positiveSum {J : Type} [Fintype J] (f : J → ZMod p) (g : J → QZ)
    (zero : ∑ v, f v = 0) (eq : ∀ v, zmodToQZ p (f v) = g v) : ∑ v, g v = 0 := by
  simp_rw [← eq]
  rw [← map_sum,zero,map_zero]

abbrev fibreChars (p : ℕ) [Fact p.Prime] {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (_r : H →ₜ* G) := ↥(scalarChars p H)
end

local notation "Ω" => AlgebraicClosure ℚ
variable {K : FiniteSubfield} (S : Set (HeightOneSpectrum (𝓞 K.1))) [Fintype S]
  (e : ∀ v : S, Ω →ₐ[K.1] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 K.1)).adicCompletion K.1))
  {p : ℕ} [Fact p.Prime] (cover : ∀ v : HeightOneSpectrum (𝓞 K.1), (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ S)
  (parity : Odd p ∨ IsTotallyComplex K.1)
local notation "φ" => gsFinFamily S e
local notation "D" => gsRoots S p
set_option quotPrecheck false
local notation "G" => galUnramifiedOutside K.1 Ω S
local notation "L" => GroundTheory.ProfCoh.maxUnramifiedOutside K.1 Ω S
local notation "M" => zmodRep.{0} G p
local notation "B" => dualRep D M
local notation "I₀" => gsLocalInvRootsQZ S e p


local instance : IsDiscreteRep B := isDiscreteRep_dualRep D M
local instance (v : S) : IsDiscreteRep (Rep.res ((φ) v).toMonoidHom B) :=
  isDiscreteRep_res_dualRep_of_finite D M ((φ) v)

include cover parity in
theorem ordinaryCharacters (h : hasRoots K.1 p) :
    ∃ P : (v : S) → fibreChars p ((φ) v) ≃ₗ[ZMod p] Module.Dual (ZMod p) (fibreChars p ((φ) v)),
      ∀ x : ∀ v, fibreChars p ((φ) v),
        (∀ y : scalarChars p G, ∑ v, P v (x v) (pullChar ((φ) v) y) = 0) →
          ∃ z : scalarChars p G, ∀ v, pullChar ((φ) v) z = x v := by
  let a (v : S) := (charComparison (Rep.res ((φ) v).toMonoidHom M)
    (AddEquiv.ulift : ULift.{0} (ZMod p) ≃+ ZMod p) (fun _ _ => rfl)).choose
  let b (v : S) := (charComparison (Rep.res ((φ) v).toMonoidHom B)
    (dualScalar S h) (fun g => dualFixed S h ((φ) v g))).choose
  have localResult (v : S) := localLinear (p:=p) (a v) (b v)
    (ptLocalPairing φ D M I₀ v (show 1+1=2 from rfl))
    (finitePerfect S e cover M (nsmul_zmodRep_eq_zero _ p) v)
  let P := fun v => (localResult v).choose
  refine ⟨P,?_⟩
  intro x ann
  have lift := finiteCharacterImage S e cover parity h (fun v => (a v).symm (x v)) (fun y => by
    exact positiveSum (fun v => P v (x v) (pullChar ((φ) v) y)) _ (ann y)
      (fun v => (localResult v).choose_spec _ _))
  exact ⟨lift.choose,fun v => (lift.choose_spec v).trans ((a v).apply_symm_apply _)⟩
end
end PhaseFourteen
#check @PhaseFourteen.localLinear
#print axioms PhaseFourteen.localLinear
#check @PhaseFourteen.fibreChars
#print axioms PhaseFourteen.fibreChars
#check @PhaseFourteen.ordinaryCharacters
#print axioms PhaseFourteen.ordinaryCharacters
#check @PhaseFourteen.positiveSum
#print axioms PhaseFourteen.positiveSum
