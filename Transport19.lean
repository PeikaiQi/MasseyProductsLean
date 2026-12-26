import Interfaces19

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

variable {p : ℕ} [Fact p.Prime]
section
variable {F Y : Type} [Field F] [Field Y] (i : F →+* Y)
def rootMap : rootModule p F →+ rootModule p Y where
  toFun x := Additive.ofMul (restrictRootsOfUnity i.toMonoidHom p x.toMul)
  map_zero' := congrArg Additive.ofMul (map_one _)
  map_add' x y := congrArg Additive.ofMul (map_mul _ _ _)

theorem rootInj : Function.Injective (rootMap (p:=p) i) := by
  intro x y h
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  apply i.injective
  exact congrArg (fun z : rootModule p Y => z.toMul.val.val) h

def rootEq (h : Nat.card (rootsOfUnity p F)=p) (k : Nat.card (rootsOfUnity p Y)=p) :
    rootModule p F ≃+ rootModule p Y := by
  haveI : Finite (rootsOfUnity p Y) := Nat.finite_of_card_ne_zero (by rw [k];exact NeZero.ne _)
  exact AddEquiv.ofBijective (rootMap i)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨rootInj i,h.trans k.symm⟩)

end
section
variable {K X Y : Type} [Field K] [NumberField K] [Field X] [Algebra K X] [IsGalois K X]
    [Field Y] [Algebra K Y] [IsGalois K Y] (U : Set (Places K)) (c : X ≃ₐ[K] Y)
    (F : FiniteGaloisIntermediateField K X) {ζ : F} (prim : IsPrimitiveRoot ζ p)
local notation "L" => GroundTheory.ProfCoh.maxUnramifiedOutside K Y U
local notation "j" => (GroundTheory.ProfCoh.maxUnramifiedOutside K Y U).val
local notation "C" => autChange (stageIso U c)


def matchRoots (hz : IsPrimitiveRoot ζ p) (sz : Nat.card (rootsOfUnity p L) = p) :
    rootModule p F ≃+ rootModule p L := by
  let f := (c.toAlgHom.comp F.toIntermediateField.val).toRingHom
  have k := (hz.map_of_injective f.injective).card_rootsOfUnity
  exact (rootEq f hz.card_rootsOfUnity k).trans (rootEq (j).toRingHom sz k).symm

theorem matchVal (size : Nat.card (rootsOfUnity p L) = p) (x : rootModule p F) :
    (j) (matchRoots U c F prim size x).toMul.val.val = c (x.toMul.val.val : X) := by
  let f := (c.toAlgHom.comp F.toIntermediateField.val).toRingHom
  have k := (prim.map_of_injective f.injective).card_rootsOfUnity
  let a := rootEq f prim.card_rootsOfUnity k
  let b := rootEq (j).toRingHom size k
  exact congrArg (fun t : rootModule p Y => t.toMul.val.val) (b.apply_symm_apply (a x))

theorem changeGlobal (g : Gal(X/K)) (y : L) :
    (j) ((C) (restrictionS K X U g) y) = c (g (c.symm ((j) y))) := by
  exact congrArg c (g.restrictNormal_commutes
    (TauCeti.RestrictedRamification.maxUnramifiedOutside K X U) ((stageIso U c).symm y))

theorem matchAction (size : Nat.card (rootsOfUnity p L) = p) (g : Gal(X/K)) (x : rootModule p F) :
    matchRoots U c F prim size (Additive.ofMul
      (restrictRootsOfUnity ((AlgEquiv.restrictNormalHom F.toIntermediateField g).toMonoidHom) p x.toMul)) =
    Additive.ofMul (restrictRootsOfUnity ((C) (restrictionS K X U g)) p
      (matchRoots U c F prim size x).toMul) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  apply (j).injective
  refine (matchVal U c F prim size _).trans ?_
  refine Eq.trans ?_ (changeGlobal U c g (matchRoots U c F prim size x).toMul.val.val).symm
  rw [matchVal U c F prim size,c.symm_apply_apply]
  exact congrArg c (g.restrictNormal_commutes F.toIntermediateField x.toMul.val.val)
end

end
end PhaseNineteen


set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

section
variable {P G M N L : Type} [Group P] [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
def changeHom (P G M : Type) [AddCommGroup M] (r : N ≃+ L) :
    InternalHom P M N ≃+ InternalHom G M L where
  toFun f := InternalHom.of G (r.toAddMonoidHom.comp f.toAddMonoidHom)
  invFun f := InternalHom.of P (r.symm.toAddMonoidHom.comp f.toAddMonoidHom)
  left_inv f := InternalHom.ext (AddMonoidHom.ext fun _ => r.symm_apply_apply _)
  right_inv f := InternalHom.ext (AddMonoidHom.ext fun _ => r.apply_symm_apply _)
  map_add' f g := InternalHom.ext (AddMonoidHom.ext fun _ => r.map_add _ _)

variable [DistribMulAction P M] [DistribMulAction P N]
    [DistribMulAction G M] [DistribMulAction G L]
theorem changeHomLaw (r : N ≃+ L) (u : P) (v : G)
    (hi : ∀ x : M, u⁻¹ • x = v⁻¹ • x) (hr : ∀ x : N,r (u • x)=v • r x)
    (f : InternalHom P M N) :
    changeHom P G M r (u • f)=v • changeHom P G M r f := by
  apply InternalHom.ext
  apply AddMonoidHom.ext
  intro x
  change r (u • f.toAddMonoidHom (u⁻¹ • x)) = v • r (f.toAddMonoidHom (v⁻¹ • x))
  rw [hi,hr]
end
section
attribute [local instance 2000] Rep.hV2
attribute [local instance] PhaseEighteen.discSp PhaseEighteen.discT
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (a : H ≃ₜ* G) {J : Type} {W : J → Type} [∀ j, Group (W j)] [∀ j,TopologicalSpace (W j)]
    [∀ j,IsTopologicalGroup (W j)] (s : ∀ j,W j →ₜ* H)
    (R : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep R]
    {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [DistribMulAction H Y] [ContinuousSMul H Y]
    (c : Y ≃+ R)

def changeKernel (eqAct : ∀ g x,c (g • x)=R.ρ (a g) (c x)) :
    letI : DistribMulAction G R := actualAction R
    letI : ContinuousSMul G R := actualContinuous R
    letI := restrictAction R a.toContinuousMonoidHom
    letI : ContinuousSMul H R := changedContinuous (M:=R) a
    shaOne s Y ≃+ shaOne s R :=
  by
    letI : DistribMulAction G R := actualAction R
    letI : ContinuousSMul G R := actualContinuous R
    letI := restrictAction R a.toContinuousMonoidHom
    letI : ContinuousSMul H R := changedContinuous (M:=R) a
    exact shaChangeOne s c eqAct
end

end
end PhaseNineteen



open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (B : Finset (Places K))
abbrev unramifiedStage := TauCeti.RestrictedRamification.maxUnramifiedOutside K (SeparableClosure K) (↑B)
variable (F : FiniteGaloisIntermediateField K (unramifiedStage B))
abbrev cycloStageRestriction : GalS K B →ₜ* (F ≃ₐ[K] F) :=
  ⟨AlgEquiv.restrictNormalHom F.toIntermediateField,InfiniteGalois.restrictNormalHom_continuous F.toIntermediateField⟩
local instance rootTopology : TopologicalSpace (rootModule p F) := ⊥
local instance rootDiscrete : DiscreteTopology (rootModule p F) := ⟨rfl⟩
def cycloAutAction : DistribMulAction (F ≃ₐ[K] F) (rootModule p F) where
  smul σ x := Additive.ofMul (restrictRootsOfUnity σ.toMonoidHom p x.toMul)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add σ x y := congrArg Additive.ofMul (map_mul _ _ _)
  smul_zero σ := congrArg Additive.ofMul (map_one _)
attribute [local instance] cycloAutAction
def stageRootAction : DistribMulAction (GalS K B) (rootModule p F) := DistribMulAction.compHom _ (cycloStageRestriction B F).toMonoidHom
attribute [local instance] stageRootAction
local instance stageRootContinuous : ContinuousSMul (GalS K B) (rootModule p F) :=
  finiteInflatedActionContinuous (A:=rootModule p F) (cycloStageRestriction B F)

end
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
    (e : placeEmbeddings K) (B T : Finset (Places K))
    (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (GalS K B) A] [ContinuousSMul (GalS K B) A]
abbrev enlargeMap : GalS K (B∪T : Finset (Places K)) →ₜ* GalS K B := transition K (show (↑B : Set (Places K))⊆(↑(B∪T : Finset (Places K)) : Set (Places K)) from fun _ h => Finset.mem_union_left _ h)
local instance pulledStageAction : DistribMulAction (GalS K (B∪T : Finset _)) A := restrictAction A (enlargeMap B T)
local instance pulledStageContinuous : ContinuousSMul (GalS K (B∪T : Finset _)) A :=
  ⟨(continuous_smul (M:=GalS K B) (X:=A)).comp (((enlargeMap B T).continuous.comp continuous_fst).prodMk continuous_snd)⟩

end
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
    (e : placeEmbeddings K) (B T : Finset (Places K))
    (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
abbrev mixedLocal (U : Finset (Places K)) [DistribMulAction (GalS K U) A] [ContinuousSMul (GalS K U) A] (j : allPlaces K) :=
  let r := restrictedLoc K e U j
  letI := restrictAction A r
  letI : ContinuousSMul (AbsoluteGaloisGroup (placeField K j)) A :=
    ⟨(continuous_smul (M:=GalS K U) (X:=A)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  H1 (AbsoluteGaloisGroup (placeField K j)) A
variable [DistribMulAction (GalS K (B∪T : Finset _)) A] [ContinuousSMul (GalS K (B∪T : Finset _)) A]
    [Fintype (oldPlaceIndex B)] [DecidableEq (oldPlaceIndex B)]
abbrev mixedOldPair := (j : oldPlaceIndex B) → mixedLocal e A (B∪T) (actualPlace j) ≃+ Module.Dual (ZMod p) (oldLocalChars (p:=p) B j)
abbrev mixedNewPair := (v : ↥T) → mixedLocal e A (B∪T) (.inl v.val) ≃+ Module.Dual (ZMod p) (newLocalChars (p:=p) v.val)

end
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
    (e : placeEmbeddings K) (B T : Finset (Places K)) (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (GalS K (B∪T : Finset _)) A] [ContinuousSMul (GalS K (B∪T : Finset _)) A]
def rationalFiniteTate := ∃ (P : mixedOldPair (p:=p) e B T A) (Q : mixedNewPair (p:=p) e B T A),
    ∀ (b : (j : oldPlaceIndex B) → mixedLocal e A (B∪T) (actualPlace j)) (c : (v : ↥T) → mixedLocal e A (B∪T) (.inl v.val)),
    (∀ x : globalChars p K (B∪T : Finset _),(∑ j,rationalInvariantMap (P j (b j) (oldRestriction e B T x j)))+
      ∑ v : ↥T,rationalInvariantMap (Q v (c v) (charLoc (fun q => e (.inl q)) (B∪T : Finset _) v.val x))=0) →
    ∃ d : H1 (GalS K (B∪T : Finset _)) A,(∀ j,localRestrictionOne (restrictedLoc K e (↑(B∪T)) (actualPlace j)) d=b j) ∧
      ∀ v : ↥T,localRestrictionOne (restrictedLoc K e (↑(B∪T)) (.inl v.val)) d=c v
variable (F : FiniteGaloisIntermediateField K (unramifiedStage B))
attribute [local instance] rootTopology rootDiscrete cycloAutAction stageRootAction stageRootContinuous pulledStageAction pulledStageContinuous
def rationalRootPairing := rationalFiniteTate (p:=p) e B T (rootModule p F)

end
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)] (e : placeEmbeddings K)
def rootPoitouTate := ∀ (B : Finset (Places K)),primesOverP K p⊆B →
  ∀ (F : FiniteGaloisIntermediateField K (unramifiedStage B)) (ζ : F),IsPrimitiveRoot ζ p →
    ∀ T : Finset (Places K),Disjoint B T → rationalRootPairing (p:=p) e B T F

end

end MasseyResearch
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

open CategoryTheory
abbrev locCoh {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M] (a : H →ₜ* G) :=
  letI := restrictAction M a
  letI : ContinuousSMul H M := ⟨(continuous_smul (M:=G) (X:=M)).comp
    ((a.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  H1 H M

section
variable {G F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {I : Type} {H J : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, Group (J i)] [∀ i, TopologicalSpace (J i)]
    [∀ i, IsTopologicalGroup (J i)]
    (r : ∀ i, H i →ₜ* G) (s : ∀ i, J i →ₜ* F)
    (a : F ≃ₜ* G) (b : ∀ i, J i ≃ₜ* H i)
    (sq : ∀ i y, a (s i y) = r i (b i y))
    {M N W Z : Type}
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction F N] [ContinuousSMul F N]
    [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W] [DistribMulAction G W] [ContinuousSMul G W]
    [AddCommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z] [DistribMulAction F Z] [ContinuousSMul F Z]
    (c : M ≃+ N) (hc : ∀ g x, c (a g • x) = g • c x)

include sq in
theorem moveLoc (i : I) : ∃ u : locCoh M (r i) ≃+ locCoh N (s i), ∀ x : H1 G M,
    localRestrictionOne (s i) (coOne a c hc x) = u (localRestrictionOne (r i) x) := by
  letI := restrictAction M (r i)
  letI : ContinuousSMul (H i) M := ⟨(continuous_smul (M:=G) (X:=M)).comp (((r i).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  letI := restrictAction N (s i)
  letI : ContinuousSMul (J i) N := ⟨(continuous_smul (M:=F) (X:=N)).comp (((s i).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have ht (g : J i) (x : M) : c (b i g • x) = g • c x := by
    change c (r i (b i g) • x) = s i g • c x
    rw [← sq,hc]
  let e := coOne (b i) c ht
  refine ⟨e,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [e,coOne,explicitMap1Equiv_apply,localRestrictionOne,explicitMap1_mk]
  apply congrArg (H1pi (J i) N)
  apply Subtype.ext
  funext y
  change c (z.val (a (s i y))) = c (z.val (r i (b i y)))
  rw [sq]

end
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {J : Type} {L : J → Type} [∀ j, Group (L j)] [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
  (r : ∀ j, L j →ₜ* G)
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] (act : ∀ (g : G) (x : A), g • x = A.ρ g x)

include act in
theorem readLoc (j : J) :
    ∃ u : cohomology (Rep.res (r j).toMonoidHom A) 1 ≃+ locCoh A (r j), ∀ x : cohomology A 1,
      u (ptRes r A j 1 x) = localRestrictionOne (r j) ((compareOne A act).choose x) := by
  letI := restrictAction A (r j)
  letI : ContinuousSMul (L j) A := ⟨(continuous_smul (M:=G) (X:=A)).comp
    (((r j).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let T := Rep.res (r j).toMonoidHom A
  have ht : ∀ (g : L j) (x : T), g • x = T.ρ g x := fun g x => act (r j g) x
  refine ⟨(compareOne T ht).choose,fun x => ?_⟩
  exact naturalOne A act T ht (r j) (𝟙 _) (fun _ _ => rfl) x
end
section
variable {p : ℕ} [Fact p.Prime] {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y]
def asLinear : (Y →+ ZMod p) ≃+ Module.Dual (ZMod p) Y where
  toFun f := AddMonoidHom.toZModLinearMap p f
  invFun f := f.toAddMonoidHom
  left_inv f := AddMonoidHom.ext fun _ => rfl
  right_inv f := LinearMap.ext fun _ => rfl
  map_add' f g := LinearMap.ext fun _ => rfl
end
end
end PhaseNineteen

#check @PhaseNineteen.rootMap
#print axioms PhaseNineteen.rootMap
#check @PhaseNineteen.rootInj
#print axioms PhaseNineteen.rootInj
#check @PhaseNineteen.rootEq
#print axioms PhaseNineteen.rootEq
#check @PhaseNineteen.matchRoots
#print axioms PhaseNineteen.matchRoots
#check @PhaseNineteen.matchVal
#print axioms PhaseNineteen.matchVal
#check @PhaseNineteen.changeGlobal
#print axioms PhaseNineteen.changeGlobal
#check @PhaseNineteen.matchAction
#print axioms PhaseNineteen.matchAction
#check @PhaseNineteen.changeHom
#print axioms PhaseNineteen.changeHom
#check @PhaseNineteen.changeHomLaw
#print axioms PhaseNineteen.changeHomLaw
#check @PhaseNineteen.changeKernel
#print axioms PhaseNineteen.changeKernel
#check @MasseyResearch.enlargeMap
#print axioms MasseyResearch.enlargeMap
#check @MasseyResearch.stageRootAction
#print axioms MasseyResearch.stageRootAction
#check @MasseyResearch.rationalFiniteTate
#print axioms MasseyResearch.rationalFiniteTate
#check @MasseyResearch.rationalRootPairing
#print axioms MasseyResearch.rationalRootPairing
#check @MasseyResearch.rootPoitouTate
#print axioms MasseyResearch.rootPoitouTate
#check @PhaseNineteen.locCoh
#print axioms PhaseNineteen.locCoh
#check @PhaseNineteen.moveLoc
#print axioms PhaseNineteen.moveLoc
#check @PhaseNineteen.readLoc
#print axioms PhaseNineteen.readLoc
#check @PhaseNineteen.asLinear
#print axioms PhaseNineteen.asLinear
