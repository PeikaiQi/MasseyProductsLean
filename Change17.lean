import Descent17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open NumberField IsDedekindDomain MasseyResearch
namespace PhaseSeventeen
noncomputable section
set_option maxHeartbeats 1700000
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    (e : K ≃+* L) (v : Places K)
def changePlaces : Places K ≃ Places L :=
  HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)

theorem coverChange (p : ℕ) :
    (p : 𝓞 L) ∈ (changePlaces e v).asIdeal ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  change (RingOfIntegers.mapRingEquiv e).symm (p : 𝓞 L) ∈ v.asIdeal ↔ _
  rw [map_natCast]

theorem integerValue (x : 𝓞 K) :
    (changePlaces e v).intValuation (RingOfIntegers.mapRingEquiv e x) = v.intValuation x := by
  let f := RingOfIntegers.mapRingEquiv e
  have eq : (changePlaces e v).asIdeal = Ideal.map f v.asIdeal := by
    ext y
    exact (Ideal.symm_apply_mem_of_equiv_iff (f:=f))
  have h (n : ℕ) := (show (changePlaces e v).intValuation (f x) ≤ WithZero.exp (-(n : ℤ)) ↔
      v.intValuation x ≤ WithZero.exp (-(n : ℤ)) by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,HeightOneSpectrum.intValuation_le_pow_iff_mem,
      eq,← Ideal.map_pow,Ideal.apply_mem_of_equiv_iff])
  by_cases hx : x = 0
  · simp [hx]
  change (changePlaces e v).intValuation (f x) = _
  apply le_antisymm
  · rw [v.intValuation_eq_exp_neg_multiplicity hx]
    apply (h _).mpr
    rw [v.intValuation_eq_exp_neg_multiplicity hx]
  · have hy : f x ≠ 0 := (map_ne_zero_iff f f.injective).mpr hx
    rw [(changePlaces e v).intValuation_eq_exp_neg_multiplicity hy]
    apply (h _).mp
    rw [(changePlaces e v).intValuation_eq_exp_neg_multiplicity hy]

theorem valuationChange (x : K) :
    (changePlaces e v).valuation L (e x) = v.valuation K x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have h (t : 𝓞 K) : e (algebraMap (𝓞 K) K t) =
      algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv e t) := rfl
  rw [map_div₀,h,h,map_div₀,map_div₀]
  simp only [HeightOneSpectrum.valuation_of_algebraMap,integerValue]

open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
theorem valuedContinuous {X Y Γ : Type} [Field X] [Field Y] [LinearOrderedCommGroupWithZero Γ]
    [Valued X Γ] [Valued Y Γ] (f : X ≃+* Y)
    (h : ∀ x, Valued.v (f x) = Valued.v x) : Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt,map_zero]
  rw [(Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  obtain ⟨a,b,ha,hb,he⟩ := Valuation.exists_div_eq_of_unit Valued.v γ
  let y := a / b
  have hy : Valued.v.restrict y = γ.val := by rw [show y = a / b from rfl,map_div₀,he]
  have nz : Valued.v.restrict (f.symm y) ≠ 0 := by
    apply ne_of_gt
    rw [Valuation.restrict_pos_iff,← h (f.symm y),f.apply_symm_apply]
    exact (Valuation.restrict_pos_iff Valued.v y).mp (by rw [hy]; exact Units.zero_lt γ)
  refine ⟨Units.mk0 _ nz,trivial,?_⟩
  intro x hx
  change Valued.v.restrict x < Valued.v.restrict (f.symm y) at hx
  change Valued.v.restrict (f x) < γ.val
  rw [← hy, Valuation.restrict_lt_iff,h]
  rw [Valuation.restrict_lt_iff,← h (f.symm y), f.apply_symm_apply] at hx
  exact hx

def changeCompletion :
    v.adicCompletion K ≃+* (changePlaces e v).adicCompletion L := by
  let w := changePlaces e v
  let f := WithVal.congr (v.valuation K) (w.valuation L) e
  have h : ∀ x, Valued.v (f x) = Valued.v x := fun x => valuationChange e v x.ofVal
  have h' : ∀ y, Valued.v (f.symm y) = Valued.v y := fun y =>
    (h (f.symm y)).symm.trans (congrArg Valued.v (f.apply_symm_apply y))
  let E := UniformSpace.Completion.mapRingEquiv f (valuedContinuous f h) (valuedContinuous f.symm h')
  exact ((HeightOneSpectrum.adicCompletion.equiv K v).trans E).trans
    (HeightOneSpectrum.adicCompletion.equiv L w).symm

theorem completionSquare (x : K) :
    changeCompletion e v (algebraMap K (v.adicCompletion K) x) =
      algebraMap L ((changePlaces e v).adicCompletion L) (e x) := by
  let w := changePlaces e v
  let f := WithVal.congr (v.valuation K) (w.valuation L) e
  have h : ∀ y, Valued.v (f y) = Valued.v y := fun y => valuationChange e v y.ofVal
  exact congrArg (HeightOneSpectrum.adicCompletion.equiv L w).symm
    (UniformSpace.Completion.mapRingHom_coe (f:=f.toRingHom) (valuedContinuous f h)
      ((WithVal.equiv (v.valuation K)).symm x))
end
end PhaseSeventeen


open TauCeti TauCeti.RestrictedRamification GroundTheory.Global
namespace PhaseSeventeen
noncomputable section
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
  (e : K ≃+* L)
def closureChange := IsAlgClosure.equivOfEquiv (SeparableClosure K) (SeparableClosure L) e

theorem conjContinuous (c : SeparableClosure K ≃+* SeparableClosure L)
    (sq : ∀ x, c (algebraMap K _ x)=algebraMap L _ (e x))
    (f : AbsoluteGaloisGroup K → AbsoluteGaloisGroup L)
    (hf : ∀ g x, c.symm (f g x) = g (c.symm x)) : Continuous f := by
  letI := e.symm.toRingHom.toAlgebra
  letI := ((algebraMap K (SeparableClosure K)).comp e.symm.toRingHom).toAlgebra
  letI : IsScalarTower L K (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : SeparableClosure L →ₐ[L] SeparableClosure K :=
    { c.symm.toRingHom with
      commutes' := by
        intro x
        change c.symm (algebraMap L _ x)=algebraMap K _ (e.symm x)
        apply c.injective
        rw [c.apply_symm_apply,sq,e.apply_symm_apply] }
  have h : f = (GroundTheory.ProfCoh.decompHom K j : AbsoluteGaloisGroup K → AbsoluteGaloisGroup L) := by
    funext g
    exact ((GroundTheory.ProfCoh.decompHom_eq_iff j g (f g)).mpr (hf g)).symm
  rw [h]
  exact GroundTheory.ProfCoh.continuous_decompHom _

def conjugateBy (c : SeparableClosure K ≃+* SeparableClosure L)
    (sq : ∀ x, c (algebraMap K _ x)=algebraMap L _ (e x))
    (g : AbsoluteGaloisGroup K) : AbsoluteGaloisGroup L :=
  { ((c.symm.trans g.toRingEquiv).trans c) with
    commutes' := by
      intro x
      obtain ⟨y,rfl⟩ := e.surjective x
      change c (g (c.symm (algebraMap L _ (e y))))=_
      rw [← sq,c.symm_apply_apply,g.commutes] }

def absChange : AbsoluteGaloisGroup K ≃ₜ* AbsoluteGaloisGroup L := by
  let c := closureChange e
  have sq (x) : c (algebraMap K _ x)=algebraMap L _ (e x) :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _
  have sq' (y) : c.symm (algebraMap L _ y)=algebraMap K _ (e.symm y) := by
    apply c.injective;rw [c.apply_symm_apply,sq,e.apply_symm_apply]
  let f := conjugateBy e c sq
  let r := conjugateBy e.symm c.symm sq'
  refine { toFun:=f, invFun:=r, left_inv:=?_,right_inv:=?_,map_mul':=?_,continuous_toFun:=?_,continuous_invFun:=?_ }
  · intro g;apply AlgEquiv.ext;intro x
    change c.symm (c (g (c.symm (c x)))) = g x
    rw [c.symm_apply_apply,c.symm_apply_apply]
  · intro g;apply AlgEquiv.ext;intro x
    change c (c.symm (g (c (c.symm x)))) = g x
    rw [c.apply_symm_apply,c.apply_symm_apply]
  · intro g h;apply AlgEquiv.ext;intro x
    change c (g (h (c.symm x))) = c (g (c.symm (c (h (c.symm x)))))
    rw [c.symm_apply_apply]
  · exact conjContinuous e c sq f fun g x => c.symm_apply_apply _
  · exact conjContinuous e.symm c.symm sq' r fun g x => c.apply_symm_apply _
end
end PhaseSeventeen
#check @PhaseSeventeen.changePlaces
#print axioms PhaseSeventeen.changePlaces
#check @PhaseSeventeen.coverChange
#print axioms PhaseSeventeen.coverChange
#check @PhaseSeventeen.changeCompletion
#print axioms PhaseSeventeen.changeCompletion
#check @PhaseSeventeen.completionSquare
#print axioms PhaseSeventeen.completionSquare
#check @PhaseSeventeen.absChange
#print axioms PhaseSeventeen.absChange
