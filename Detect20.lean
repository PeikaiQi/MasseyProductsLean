import Pair20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable (e : placeEmbeddings K) (B : Finset (Places K))
    {Q A : Type} [Group Q] [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [Finite A] [DistribMulAction (GalS K B) A]
    [ContinuousSMul (GalS K B) A] [Module (ZMod p) A]
theorem detectPair (ι : ZMod p ≃+ A)
    (q : GalS K B →ₜ* Q) (sur : Function.Surjective q) (deg : (Fintype.card Q : ZMod p)≠0)
    (act : ∀ g∈q.ker,∀ x : A,g • x=x) (a : globalChars p K B) (ha : a≠0) (b : H1 (GalS K B) A) (hb : b≠0) :
    {v : Places K | v∉B ∧ charLoc (fun v => e (.inl v)) B v a≠0 ∧ localRestrictionOne (restrictedLoc K e B (.inl v)) b≠0}.Infinite := by
  classical
  obtain ⟨f,hf⟩ := QuotientAddGroup.mk_surjective b
  have eqb : H1pi _ _ f=b := hf
  obtain ⟨x,xk,ax,fx⟩ := mixedKernelWitness q.toMonoidHom sur deg act a ha f (eqb.trans_ne hb)
  have onto : Function.Surjective (stageProj B) := (restrictionQuotient K _).surjective
  obtain ⟨L,r,hr⟩ := finiteQuotientField (q.comp (stageProj B)) (sur.comp onto)
  letI : NumberField L := NumberField.of_module_finite K L
  obtain ⟨τ,hτ⟩ := splittingRestriction L
  let ρ := (stageProj B).comp (absoluteGaloisGroupMap τ)
  have ker (g) : (∃ u,absoluteGaloisGroupMap τ u=g) ↔ q (stageProj B g)=1 := by
    rw [hτ,← r.injective.eq_iff,map_one,show r (finiteProj L g) = q (stageProj B g) from hr g]
  have triv (g) (z : A) : ρ g • z=z := act _ ((ker _).mp ⟨g,rfl⟩) z
  obtain ⟨t,ht⟩ := onto x
  obtain ⟨u,hu⟩ := (ker t).mpr (ht.symm ▸ (show q x=1 from xk))
  have hx : ρ u=x := (congrArg (stageProj B) hu).trans ht
  let j (w : Places L) : SeparableClosure L →ₐ[L] SeparableClosure (w.adicCompletion L) := IsSepClosed.lift
  let y := pullChar ρ a
  obtain ⟨cf,hc⟩ := mem_Z1_iff.mp f.property
  let z : scalarChars p (AbsoluteGaloisGroup L) := ⟨fun g => ι.symm (f.val (ρ g)),
    (continuous_of_discreteTopology (f:=ι.symm)).comp (cf.comp ρ.continuous),by
      intro g h;dsimp only;rw [map_mul,hc,triv,map_add,add_comm]⟩
  let d := GroundTheory.ProfCoh.underPlace (F:=K) (L:=L)
  intro fin
  have avoid := (B.finite_toSet.union fin).biUnion (fun v _ => underFinite (L:=L) v)
  obtain ⟨w,⟨g,ag,bg⟩,out⟩ := ((absolutePair j y z u).sdiff avoid).nonempty
  have bad := fun h : d w ∈ (↑B : Set (Places K)) ∪ {v : Places K | v∉B ∧ charLoc (fun v => e (.inl v)) B v a≠0 ∧ localRestrictionOne (restrictedLoc K e B (.inl v)) b≠0} =>
    out (Set.mem_iUnion₂.mpr ⟨d w,h,rfl⟩)
  have vb : d w ∉ B := fun h => bad (Or.inl h)
  apply bad
  right
  obtain ⟨s,hs⟩ := towerLocal τ w (d w) (e (.inl (d w))) (j w)
  obtain ⟨h,hh⟩ := hs g
  let t' := stageProj B s
  let l := restrictedLoc K e (↑B) (.inl (d w)) h
  let m := absoluteGaloisGroupMap (j w) g
  have eq : ρ m=t'⁻¹*l*t' := by
    change stageProj B (absoluteGaloisGroupMap τ (absoluteGaloisGroupMap (j w) g))=_
    rw [hh,map_mul,map_mul,map_inv];rfl
  refine ⟨vb,fun he => ax ?_,fun he => fx ?_⟩
  · change a.val (ρ m)=a.val (ρ u) at ag
    have al : a.val l=0 := congrArg (fun c => c.val h) he
    rw [← hx,← ag,eq,a.property.2,a.property.2,al,add_zero,← a.property.2,inv_mul_cancel]
    simpa using (a.property.2 1 1).symm
  · have fl : f.val (ρ m)=f.val (ρ u) := ι.symm.injective bg
    have tl (c : A) : l • c=c := by
      have b' := triv m (t'⁻¹ • c)
      rw [eq,mul_smul,smul_inv_smul,mul_smul] at b'
      exact (MulAction.injective t'⁻¹) b'
    obtain ⟨c,hc'⟩ := (restrictedClassZero _ f).mp (eqb.symm ▸ he)
    rw [← hx,← fl,eq]
    exact conjugateZero20 f t' l ((hc' h).trans (by change l • c-c=0;rw [tl,sub_self])) tl
end
end PhaseTwenty
#check @PhaseTwenty.detectPair
#print axioms PhaseTwenty.detectPair
