import Change17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.Global GroundTheory.LocalField ValuativeRel TauCeti TauCeti.RestrictedRamification MasseyResearch NumberField IntermediateField
noncomputable section
namespace PhaseSeventeen
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

theorem absoluteDescent (B : Set (Places K)) (R : Subgroup (AbsoluteGaloisGroup K))
    (cls : IsClosed (R : Set (AbsoluteGaloisGroup K)))
    (kill : ∀ v ∉ B, ∀ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
        (g : AbsoluteGaloisGroup (v.adicCompletion K)), g ∈ inertia (v.adicCompletion K) → absoluteGaloisGroupMap τ g ∈ R) :
    (restrictionS K (SeparableClosure K) B).ker ≤ R := by
    intro y hk
    have sub : fixedField R ≤ maxUnramifiedOutside K (SeparableClosure K) B := by
      intro a ha
      let E := adjoin K ({a} : Set (SeparableClosure K))
      haveI : FiniteDimensional K E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
      haveI : NumberField E := NumberField.of_module_finite K _
      refine (GroundTheory.ProfCoh.mem_maxUnramifiedOutside_iff B).mpr ⟨E,inferInstance,?_,mem_adjoin_simple_self K a⟩
      intro v hv
      apply fixedToUnramified
      intro τ g hg
      have le : R ≤ E.fixingSubgroup := by
        apply (IntermediateField.le_iff_le R E).mp
        exact adjoin_simple_le_iff.mpr ha
      apply le
      exact kill v hv τ g hg
    change y ∈ R
    have eq : (fixedField R).fixingSubgroup = R := InfiniteGalois.fixingSubgroup_fixedField ⟨R,cls⟩
    rw [← eq]
    apply IntermediateField.fixingSubgroup_antitone sub
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    let z : maxUnramifiedOutside K (SeparableClosure K) B := ⟨a,ha⟩
    exact (AlgEquiv.restrictNormal_commutes y _ z).symm.trans
      (congrArg (fun f : GalS K B => (f z).val) hk)

variable (e : K ≃+* L) (c : SeparableClosure K ≃+* SeparableClosure L)
    (sq : ∀ x, c (algebraMap K _ x)=algebraMap L _ (e x))

def conjMap (sq : ∀ x, c (algebraMap K _ x)=algebraMap L _ (e x)) : AbsoluteGaloisGroup K →ₜ* AbsoluteGaloisGroup L where
  toMonoidHom := MonoidHom.mk' (conjugateBy e c sq) (by
    intro g h;apply AlgEquiv.ext;intro x
    change c (g (h (c.symm x))) = c (g (c.symm (c (h (c.symm x)))))
    rw [c.symm_apply_apply])
  continuous_toFun := conjContinuous e c sq _ fun g x => c.symm_apply_apply _

theorem inverseSq (sq : ∀ x, c (algebraMap K _ x)=algebraMap L _ (e x)) (y : L) :
    c.symm (algebraMap L _ y)=algebraMap K _ (e.symm y) := by
  apply c.injective;rw [c.apply_symm_apply,sq,e.apply_symm_apply]

theorem inverseConj (g : AbsoluteGaloisGroup K) :
    conjMap e.symm c.symm (inverseSq e c sq) (conjMap e c sq g) = g := by
  apply AlgEquiv.ext;intro x
  change c.symm (c (g (c.symm (c x)))) = g x
  rw [c.symm_apply_apply,c.symm_apply_apply]

theorem castResidue (v : Places K) (m : ℕ) :
    (m : 𝓀[v.adicCompletion K]) = 0 ↔ (m : 𝓞 K) ∈ v.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,← (residueEquivInteger v).injective.eq_iff,
    map_zero,map_natCast,map_natCast]
  rfl

theorem changeInertia (v : Places K) (g : AbsoluteGaloisGroup (v.adicCompletion K))
    (hg : g ∈ inertia (v.adicCompletion K)) :
    absChange (changeCompletion e v) g ∈ inertia ((changePlaces e v).adicCompletion L) := by
  let F := v.adicCompletion K
  let F' := (changePlaces e v).adicCompletion L
  let u := closureChange (changeCompletion e v)
  have eq : (degreeMap F).ker = inertia F := ker_unramifiedDegree
  have eq' : (degreeMap F').ker = inertia F' := ker_unramifiedDegree
  apply eq'.le
  apply (unramifiedDegree_eq_one_iff _).mpr
  intro t ht
  obtain ⟨m,hm,pow⟩ := mem_unramifiedRoots_iff.mp ht
  have ht' : u.symm t ∈ unramifiedRoots F (SeparableClosure F) := by
    apply mem_unramifiedRoots_iff.mpr
    refine ⟨m,fun z => hm ((castResidue _ _).mpr ((coverChange e v m).mpr ((castResidue v m).mp z))),?_⟩
    rw [← map_pow,pow,map_one]
  have idt := (unramifiedDegree_eq_one_iff g).mp (eq.ge hg) _ ht'
  change u (g (u.symm t))=t
  rw [idt,u.apply_symm_apply]

variable (v : Places K)
def atPlace (sq : ∀ x, c (algebraMap K _ x)=algebraMap L _ (e x)) (v : Places K) (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    SeparableClosure L →ₐ[L] SeparableClosure ((changePlaces e v).adicCompletion L) where
  toRingHom := (closureChange (changeCompletion e v)).toRingHom.comp (τ.toRingHom.comp c.symm.toRingHom)
  commutes' := by
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change closureChange (changeCompletion e v) (τ (c.symm (algebraMap L _ (e y)))) = _
    rw [← sq,c.symm_apply_apply,τ.commutes,IsScalarTower.algebraMap_apply K (v.adicCompletion K),
        IsScalarTower.algebraMap_apply L ((changePlaces e v).adicCompletion L)]
    unfold closureChange
    rw [IsAlgClosure.equivOfEquiv_algebraMap,completionSquare]

theorem localSquare (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (g : AbsoluteGaloisGroup (v.adicCompletion K)) :
    conjMap e c sq (absoluteGaloisGroupMap τ g) =
    absoluteGaloisGroupMap (atPlace e c sq v τ) (absChange (changeCompletion e v) g) := by
  apply AlgEquiv.ext;intro x
  let u := closureChange (changeCompletion e v)
  let j := atPlace e c sq v τ
  apply j.injective
  refine Eq.trans ?_ (absoluteGaloisGroupMap_commutes j _ x).symm
  change u (τ (c.symm (c (absoluteGaloisGroupMap τ g (c.symm x))))) = u (g (u.symm (u (τ (c.symm x)))))
  rw [c.symm_apply_apply,u.symm_apply_apply,absoluteGaloisGroupMap_commutes]

theorem stageExists (A : Set (Places K)) (B : Set (Places L))
    (h : ∀ v, changePlaces e v ∈ B ↔ v ∈ A) :
    ∃ t : GalS K A →ₜ* GalS L B, ∀ g, t (restrictionS K (SeparableClosure K) A g) =
      restrictionS L (SeparableClosure L) B (conjMap e c sq g) := by
  let r := restrictionS K (SeparableClosure K) A
  let f := (restrictionS L (SeparableClosure L) B).comp (conjMap e c sq)
  have le : r.ker ≤ f.ker := by
    apply absoluteDescent A _ (isClosed_singleton.preimage f.continuous)
    intro v hv τ g hg
    change restrictionS L (SeparableClosure L) B (conjMap e c sq (absoluteGaloisGroupMap τ g)) = 1
    rw [localSquare]
    exact localToGaloisGroupS_eq_one_of_mem_inertia L (mt (h v).mp hv) _ (changeInertia e v g hg)
  have sur : Function.Surjective r := (restrictionQuotient K A).surjective
  let t := r.toMonoidHom.liftOfSurjective sur ⟨f.toMonoidHom,le⟩
  have eq (x) : t (r x)=f x := r.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ x
  have ct : Continuous t := by
    apply (restrictionQuotient K A).continuous_iff.mpr
    rw [show t ∘ restrictionS K (SeparableClosure K) A = f from funext eq]
    exact f.continuous
  exact ⟨⟨t,ct⟩,eq⟩

theorem placeInv (w : Places L) : changePlaces e (changePlaces e.symm w) = w := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext y
  change (RingOfIntegers.mapRingEquiv e.symm).symm ((RingOfIntegers.mapRingEquiv e).symm y) ∈ w.asIdeal ↔ _
  have eq : (RingOfIntegers.mapRingEquiv e.symm).symm ((RingOfIntegers.mapRingEquiv e).symm y) = y :=
    Subtype.ext (e.apply_symm_apply y.val)
  rw [eq]

def across {A : Set (Places K)} {B : Set (Places L)}
    (h : ∀ v, changePlaces e v ∈ B ↔ v ∈ A) : GalS K A ≃ₜ* GalS L B := by
  let c := closureChange e
  have sq (x) : c (algebraMap K _ x)=algebraMap L _ (e x) := IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _
  let f := (stageExists e c sq A B h).choose
  have hf := (stageExists e c sq A B h).choose_spec
  have t (w) : changePlaces e.symm w ∈ A ↔ w ∈ B := by rw [← h,placeInv]
  let r := (stageExists e.symm c.symm (inverseSq e c sq) B A t).choose
  have hr := (stageExists e.symm c.symm (inverseSq e c sq) B A t).choose_spec
  refine { toFun := f, invFun := r, map_mul' := map_mul f, continuous_toFun := f.continuous,
           continuous_invFun := r.continuous, left_inv := ?_, right_inv := ?_ }
  · intro y
    obtain ⟨x,rfl⟩ := (restrictionQuotient K A).surjective y
    dsimp only [r,f]
    rw [hf,hr,inverseConj]
  · intro y
    obtain ⟨x,rfl⟩ := (restrictionQuotient L B).surjective y
    dsimp only [r,f]
    rw [hr,hf]
    exact congrArg (restrictionS L (SeparableClosure L) B)
      (inverseConj e.symm c.symm (inverseSq e c sq) x)

theorem acrossSpec {A : Set (Places K)} {B : Set (Places L)}
    (h : ∀ v, changePlaces e v ∈ B ↔ v ∈ A) (g : AbsoluteGaloisGroup K) :
    across e h (restrictionS K (SeparableClosure K) A g) =
      restrictionS L (SeparableClosure L) B (absChange e g) :=
  (stageExists e (closureChange e) (fun _ => IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _) A B h).choose_spec g
end PhaseSeventeen
end
#check @PhaseSeventeen.absoluteDescent
#print axioms PhaseSeventeen.absoluteDescent
#check @PhaseSeventeen.inverseConj
#print axioms PhaseSeventeen.inverseConj
#check @PhaseSeventeen.changeInertia
#print axioms PhaseSeventeen.changeInertia
#check @PhaseSeventeen.localSquare
#print axioms PhaseSeventeen.localSquare
#check @PhaseSeventeen.stageExists
#print axioms PhaseSeventeen.stageExists
#check @PhaseSeventeen.placeInv
#print axioms PhaseSeventeen.placeInv
#check @PhaseSeventeen.across
#print axioms PhaseSeventeen.across
#check @PhaseSeventeen.acrossSpec
#print axioms PhaseSeventeen.acrossSpec
