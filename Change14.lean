import ReverseStage
open TauCeti TauCeti.RestrictedRamification MasseyResearch NumberField IsDedekindDomain
namespace PhaseFourteen
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 130000
section
variable {K X Y : Type} [Field K] [Field X] [Field Y] [Algebra K X] [Algebra K Y]
  [IsGalois K X] [IsGalois K Y]
theorem autContinuous (c : X ≃ₐ[K] Y) : Continuous (c.autCongr : Gal(X/K) → Gal(Y/K)) := by
  have eq : (c.autCongr : Gal(X/K) → Gal(Y/K)) =
      (GroundTheory.ProfCoh.decompHom K c.symm.toAlgHom : Gal(X/K) → Gal(Y/K)) := by
    funext g
    symm
    apply (GroundTheory.ProfCoh.decompHom_eq_iff c.symm.toAlgHom g (c.autCongr g)).mpr
    intro x
    change c.symm (c (g (c.symm x))) = g (c.symm x)
    rw [c.symm_apply_apply]
  rw [eq]
  exact GroundTheory.ProfCoh.continuous_decompHom _

def autChange (c : X ≃ₐ[K] Y) : Gal(X/K) ≃ₜ* Gal(Y/K) where
  toMulEquiv := c.autCongr
  continuous_toFun := autContinuous c
  continuous_invFun := autContinuous c.symm

variable [NumberField K] (U : Set (Places K))
theorem carries (c : X ≃ₐ[K] Y) {x : X} (hx : x ∈ maxUnramifiedOutside K X U) :
    c x ∈ maxUnramifiedOutside K Y U := by
  obtain ⟨E,hf,hu,he⟩ := (GroundTheory.ProfCoh.mem_maxUnramifiedOutside_iff U).mp hx
  refine (GroundTheory.ProfCoh.mem_maxUnramifiedOutside_iff U).mpr
    ⟨E.map c.toAlgHom,(E.equivMap c.toAlgHom).toLinearEquiv.finiteDimensional,?_,⟨x,he,rfl⟩⟩
  intro v hv
  exact ((RingOfIntegers.mapAlgEquiv (k:=K) (E.equivMap c.toAlgHom)).isUnramifiedIn_iff v.asIdeal).mp (hu v hv)

def stageIso (c : X ≃ₐ[K] Y) : maxUnramifiedOutside K X U ≃ₐ[K] maxUnramifiedOutside K Y U where
  toFun x := ⟨c x,carries U c x.property⟩
  invFun y := ⟨c.symm y,carries U c.symm y.property⟩
  left_inv x := Subtype.ext (c.symm_apply_apply _)
  right_inv y := Subtype.ext (c.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul c _ _)
  map_add' x y := Subtype.ext (map_add c _ _)
  commutes' k := Subtype.ext (c.commutes k)

theorem chosenSquare (c : SeparableClosure K ≃ₐ[K] Y) (v : Places K)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (d : SeparableClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K] AlgebraicClosure (v.adicCompletion K))
    (σ : AbsoluteGaloisGroup (v.adicCompletion K)) :
    autChange (stageIso U c) (localToGaloisGroupS K U v τ σ) =
      GroundTheory.ProfCoh.decompHomS (v.adicCompletion K) U
      (((d.restrictScalars K).toAlgHom.comp τ).comp c.symm.toAlgHom) (autChange d σ) := by
  let ι := ((d.restrictScalars K).toAlgHom.comp τ).comp c.symm.toAlgHom
  let j := ι.comp (GroundTheory.ProfCoh.maxUnramifiedOutside K Y U).val
  apply AlgEquiv.ext
  intro y
  apply j.injective
  refine Eq.trans ?_ (GroundTheory.ProfCoh.decompHom_apply j (d.autCongr σ) y).symm
  let a := (stageIso U c).symm y
  change d (τ (c.symm (c ((localToGaloisGroupS K U v τ σ a :
    maxUnramifiedOutside K (SeparableClosure K) U) : SeparableClosure K)))) =
    d (σ (d.symm (d (τ a))))
  rw [c.symm_apply_apply,d.symm_apply_apply]
  apply congrArg d
  exact (congrArg τ ((absoluteGaloisGroupMap τ σ).restrictNormal_commutes
    (maxUnramifiedOutside K (SeparableClosure K) U) a)).trans
      (absoluteGaloisGroupMap_commutes τ σ a)
end
end
end PhaseFourteen
#check @PhaseFourteen.autContinuous
#print axioms PhaseFourteen.autContinuous
#check @PhaseFourteen.autChange
#print axioms PhaseFourteen.autChange
#check @PhaseFourteen.carries
#print axioms PhaseFourteen.carries
#check @PhaseFourteen.stageIso
#print axioms PhaseFourteen.stageIso
#check @PhaseFourteen.chosenSquare
#print axioms PhaseFourteen.chosenSquare
