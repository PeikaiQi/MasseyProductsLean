import Low15
set_option linter.all false
noncomputable section
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {p : ℕ} [Fact p.Prime] {R : Type} [Field R] [TopologicalSpace R] [DiscreteTopology R]
  [DistribMulAction G R] [ContinuousSMul G R] (triv : ∀ (g : G) (a : R), g • a=a)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

abbrev restrictAction (M : Type) [AddCommGroup M] [DistribMulAction G M] (φ : H →ₜ* G) :=
  DistribMulAction.compHom M φ.toMonoidHom
def localRestrictionTwo (φ : H →ₜ* G) :
    letI := restrictAction M φ
    letI : ContinuousSMul H M := ⟨(continuous_smul (M:=G) (X:=M)).comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    H2 G M →+ H2 H M := by
  letI := restrictAction M φ
  letI : ContinuousSMul H M := ⟨(continuous_smul (M:=G) (X:=M)).comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  exact explicitMap2 G M H M φ (AddMonoidHom.id M) continuous_id (fun _ _ => rfl)
end MasseyResearch
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M W : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W] [DistribMulAction G W] [ContinuousSMul G W]
    {J : Type} {L : J → Type} [∀ j, Group (L j)] [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
    (φ : ∀ j, L j →ₜ* G)
def localRestrictionOne (r : H →ₜ* G) :
    letI := restrictAction M r
    letI : ContinuousSMul H M := ⟨(continuous_smul (M:=G) (X:=M)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    H1 G M →+ H1 H M := by
  letI := restrictAction M r
  letI : ContinuousSMul H M := ⟨(continuous_smul (M:=G) (X:=M)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  exact explicitMap1 G M H M r (AddMonoidHom.id M) continuous_id (fun _ _ => rfl)

def shaOne (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] :
    AddSubgroup (H1 G M) := ⨅ j, (localRestrictionOne (M:=M) (φ j)).ker
theorem pushPreservesOne (f : M →+[G] W) (r : H →ₜ* G) (x : H1 G M) (hx : localRestrictionOne r x=0) :
    localRestrictionOne r (explicitCoeff1 G M f continuous_of_discreteTopology x)=0 := by
  letI := restrictAction M r
  letI : ContinuousSMul H M := ⟨(continuous_smul (M:=G) (X:=M)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  letI := restrictAction W r
  letI : ContinuousSMul H W := ⟨(continuous_smul (M:=G) (X:=W)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let f' : M →+[H] W := { f.toAddMonoidHom with map_smul' := fun h x => f.map_smul (r h) x }
  have square : localRestrictionOne r (explicitCoeff1 G M f continuous_of_discreteTopology x) =
      explicitCoeff1 H M f' continuous_of_discreteTopology (localRestrictionOne r x) := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    simp only [localRestrictionOne,explicitCoeff1_mk,explicitMap1_mk]
    rfl
  rw [square,hx,map_zero]
noncomputable def pushShaOne (f : M →+[G] W) : shaOne φ M →+ shaOne φ W :=
  ((explicitCoeff1 G M f continuous_of_discreteTopology).comp (shaOne φ M).subtype).codRestrict _ (by
    intro x;apply AddSubgroup.mem_iInf.mpr;intro j
    exact pushPreservesOne f (φ j) x.val (AddSubgroup.mem_iInf.mp x.property j))

def shaTwo (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] :
    AddSubgroup (H2 G M) := ⨅ j, (localRestrictionTwo (M:=M) (φ j)).ker
theorem pushPreservesTwo (f : M →+[G] W) (r : H →ₜ* G) (x : H2 G M) (hx : localRestrictionTwo r x=0) :
    localRestrictionTwo r (explicitCoeff2 G M f continuous_of_discreteTopology x)=0 := by
  letI := restrictAction M r
  letI : ContinuousSMul H M := ⟨(continuous_smul (M:=G) (X:=M)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  letI := restrictAction W r
  letI : ContinuousSMul H W := ⟨(continuous_smul (M:=G) (X:=W)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let f' : M →+[H] W := { f.toAddMonoidHom with map_smul' := fun h x => f.map_smul (r h) x }
  have square : localRestrictionTwo r (explicitCoeff2 G M f continuous_of_discreteTopology x) =
      explicitCoeff2 H M f' continuous_of_discreteTopology (localRestrictionTwo r x) := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    simp only [localRestrictionTwo,explicitCoeff2_mk,explicitMap2_mk]
    rfl
  rw [square,hx,map_zero]
noncomputable def pushShaTwo (f : M →+[G] W) : shaTwo φ M →+ shaTwo φ W :=
  ((explicitCoeff2 G M f continuous_of_discreteTopology).comp (shaTwo φ M).subtype).codRestrict _ (by
    intro x;apply AddSubgroup.mem_iInf.mpr;intro j
    exact pushPreservesTwo f (φ j) x.val (AddSubgroup.mem_iInf.mp x.property j))
end MasseyResearch
open GroundTheory.ProfCoh CategoryTheory TauCeti TauCeti.ContCohomology MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 2200000

variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] (act : ∀ (g : G) (x : A), g • x = A.ρ g x)
theorem historicalSurjective (i : ℕ) : Function.Surjective (historicalPi A i) :=
  (ModuleCat.epi_iff_surjective ((cochainsComplex A).homologyπ i)).mp inferInstance

include act in
theorem oneClosed (z : cocycles A 1) :
    (fun g => cochainOf A (cocycleι A 1 z) ![g]) ∈ Z1 G A := by
  have h : Continuous (fun g : G => (![g] : Fin 1 → G)) :=
    continuous_pi fun i => by fin_cases i; exact continuous_id
  refine ⟨mem_C1_iff.mpr ((isLocallyConstant_cochainOf (A:=A) (cocycleι A 1 z)).continuous.comp h), ?_⟩
  · apply funext
    rintro ⟨g,h⟩
    rw [d1_apply,act]
    exact OrderTwo.cocycle_one A z g h

def oneCycles (ha : ∀ (g : G) (x : A), g • x = A.ρ g x) : cocycles A 1 →+ Z1 G A :=
  AddMonoidHom.mk' (fun z => ⟨_,oneClosed A ha z⟩) (by
    intro x y
    apply Subtype.ext
    funext g
    change cochainOf A (cocycleι A 1 (x+y)) ![g] = _
    rw [map_add];rfl)

include act in
theorem oneOnto : Function.Surjective (oneCycles A act) := by
  intro z
  have hc := mem_C1_iff.mp z.property.1
  let w := mkCochain A (fun v : Fin 1 → G => z.val (v 0))
    ((IsLocallyConstant.iff_continuous _).mpr (hc.comp (continuous_apply 0)))
  have hz : ((cochainsComplex A).d 1 2).hom w = 0 := by
    apply cochainOf_injective (A:=A)
    funext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,OrderTwo.cochainOf_d_one,← act]
    exact congrFun (show d1 G A z.val = 0 from z.property.2) (v 0,v 1)
  refine ⟨(cochainsComplex A).cyclesMk w 2 (by simp) hz, ?_⟩
  apply Subtype.ext
  funext g
  exact congrArg (fun w => cochainOf A w ![g]) ((cochainsComplex A).i_cyclesMk _ _ _ hz)

include act in
theorem oneBoundaries (z : cocycles A 1) :
    historicalPi A 1 z = 0 ↔ H1pi G A (oneCycles A act z) = 0 := by
  change ((cochainsComplex A).homologyπ 1).hom z = 0 ↔ _
  rw [homologyπ_eq_zero_iff,CochainComplex.prev_nat_succ]
  refine Iff.trans ?_ (H1pi_eq_zero_iff (f:=oneCycles A act z)).symm
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨cochainOf A w Fin.elim0,funext fun g => ?_⟩
    have h := congrArg (fun c => cochainOf A c ![g]) hw
    rw [OrderTwo.cochainOf_d_zero,← act] at h
    exact h
  · rintro ⟨m,hm⟩
    refine ⟨mkCochain A (fun _ => m) (IsLocallyConstant.const m),?_⟩
    apply cochainOf_injective (A:=A)
    funext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [hv,OrderTwo.cochainOf_d_zero,← act]
    exact congrFun hm (v 0)

include act in
theorem compareOne : ∃ e : cohomology A 1 ≃+ H1 G A,
    ∀ z, e (historicalPi A 1 z) = H1pi G A (oneCycles A act z) :=
  quotientDiagram (historicalPi A 1) ((H1pi G A).comp (oneCycles A act)) (historicalSurjective A 1)
    (by
      intro y
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨z,rfl⟩ := oneOnto A act x
      exact ⟨z,rfl⟩) (oneBoundaries A act)
end
end PhaseThirteen

open GroundTheory.ProfCoh CategoryTheory TauCeti TauCeti.ContCohomology MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 2200000
variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] (act : ∀ (g : G) (x : A), g • x = A.ρ g x)
include act in
theorem twoClosed (z : cocycles A 2) :
    (fun g => cochainOf A (cocycleι A 2 z) ![g.1,g.2]) ∈ Z2 G A := by
  have h : Continuous (fun g : G × G => (![g.1,g.2] : Fin 2 → G)) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
  refine ⟨mem_C2_iff.mpr ((isLocallyConstant_cochainOf (A:=A) (cocycleι A 2 z)).continuous.comp h), ?_⟩
  · apply funext
    rintro ⟨g,h,j⟩
    rw [d2_apply,act]
    exact OrderTwo.cocycle_two A z g h j

def twoCycles (ha : ∀ (g : G) (x : A), g • x = A.ρ g x) : cocycles A 2 →+ Z2 G A :=
  AddMonoidHom.mk' (fun z => ⟨_,twoClosed A ha z⟩) (by
    intro x y
    apply Subtype.ext
    funext g
    change cochainOf A (cocycleι A 2 (x+y)) ![g.1,g.2] = _
    rw [map_add];rfl)

include act in
theorem twoOnto : Function.Surjective (twoCycles A act) := by
  intro z
  have hc := mem_C2_iff.mp z.property.1
  let w := mkCochain A (fun v : Fin 2 → G => z.val (v 0,v 1))
    ((IsLocallyConstant.iff_continuous _).mpr (hc.comp ((continuous_apply 0).prodMk (continuous_apply 1))))
  have hz : ((cochainsComplex A).d 2 3).hom w = 0 := by
    apply cochainOf_injective (A:=A)
    funext v
    have hv : v = ![v 0,v 1,v 2] := by funext i; fin_cases i <;> rfl
    rw [hv,OrderTwo.cochainOf_d_two,← act]
    exact congrFun (show d2 G A z.val = 0 from z.property.2) (v 0,v 1,v 2)
  refine ⟨(cochainsComplex A).cyclesMk w 3 (by simp) hz, ?_⟩
  apply Subtype.ext
  funext g
  exact congrArg (fun w => cochainOf A w ![g.1,g.2]) ((cochainsComplex A).i_cyclesMk _ _ _ hz)

include act in
theorem twoBoundaries (z : cocycles A 2) :
    historicalPi A 2 z = 0 ↔ H2pi G A (twoCycles A act z) = 0 := by
  change ((cochainsComplex A).homologyπ 2).hom z = 0 ↔ _
  rw [homologyπ_eq_zero_iff,CochainComplex.prev_nat_succ]
  refine Iff.trans ?_ (H2pi_eq_zero_iff (f:=twoCycles A act z)).symm
  simp only [mem_B2_iff']
  constructor
  · rintro ⟨w,hw⟩
    have h : Continuous (fun g : G => (![g] : Fin 1 → G)) :=
      continuous_pi fun i => by fin_cases i; exact continuous_id
    refine ⟨fun g => cochainOf A w ![g], (isLocallyConstant_cochainOf (A:=A) w).continuous.comp h, ?_⟩
    intro g j
    have he := congrArg (fun c => cochainOf A c ![g,j]) hw
    rw [OrderTwo.cochainOf_d_one,← act] at he
    exact he
  · rintro ⟨m,cm,hm⟩
    refine ⟨mkCochain A (fun v : Fin 1 → G => m (v 0))
      ((IsLocallyConstant.iff_continuous _).mpr (cm.comp (continuous_apply 0))),?_⟩
    apply cochainOf_injective (A:=A)
    funext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,OrderTwo.cochainOf_d_one,← act]
    exact hm (v 0) (v 1)

include act in
theorem compareTwo : ∃ e : cohomology A 2 ≃+ H2 G A,
    ∀ z, e (historicalPi A 2 z) = H2pi G A (twoCycles A act z) :=
  quotientDiagram (historicalPi A 2) ((H2pi G A).comp (twoCycles A act)) (historicalSurjective A 2)
    (by
      intro y
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨z,rfl⟩ := twoOnto A act x
      exact ⟨z,rfl⟩) (twoBoundaries A act)
end
end PhaseThirteen

open GroundTheory.ProfCoh CategoryTheory TauCeti TauCeti.ContCohomology MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 2600000
variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] (act : ∀ (g : G) (x : A), g • x = A.ρ g x)

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (B : Rep.{0} k H) [IsDiscreteRep B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction H B] [ContinuousSMul H B] (act' : ∀ (h : H) (x : B), h • x = B.ρ h x)

include act act' in
theorem naturalOne (φ : H →ₜ* G) (f : Rep.res φ.toMonoidHom A ⟶ B)
    (h : ∀ (u : H) (x : A), f.hom (φ u • x) = u • f.hom x)
    (x : cohomology A 1) :
    (compareOne B act').choose ((cohomologyMapAlong φ.toMonoidHom φ.continuous f 1).hom x) =
    explicitMap1 G A H B φ f.hom.toAddMonoidHom continuous_of_discreteTopology h
      ((compareOne A act).choose x) := by
  obtain ⟨z,rfl⟩ := historicalSurjective A 1 x
  rw [(compareOne A act).choose_spec]
  have e : (cohomologyMapAlong φ.toMonoidHom φ.continuous f 1).hom (historicalPi A 1 z) =
      historicalPi B 1 (cocyclesMapAlong φ.toMonoidHom φ.continuous f 1 z) :=
    cohomologyMapAlong_cohomologyπ φ.toMonoidHom φ.continuous f z
  rw [e,(compareOne B act').choose_spec]
  change H1pi H B _ = H1pi H B (cocyclesMap1 G A H B φ f.hom.toAddMonoidHom
    continuous_of_discreteTopology h (oneCycles A act z))
  apply congrArg (H1pi H B)
  apply Subtype.ext
  funext u
  have he := congrFun (cochainOf_cocycleι_cocyclesMapAlong φ.toMonoidHom φ.continuous f z) ![u]
  rw [show (φ.toMonoidHom ∘ ![u]) = (![φ u] : Fin 1 → G) by funext j; fin_cases j; rfl] at he
  exact he

include act act' in
theorem naturalTwo (φ : H →ₜ* G) (f : Rep.res φ.toMonoidHom A ⟶ B)
    (h : ∀ (u : H) (x : A), f.hom (φ u • x) = u • f.hom x)
    (x : cohomology A 2) :
    (compareTwo B act').choose ((cohomologyMapAlong φ.toMonoidHom φ.continuous f 2).hom x) =
    explicitMap2 G A H B φ f.hom.toAddMonoidHom continuous_of_discreteTopology h
      ((compareTwo A act).choose x) := by
  obtain ⟨z,rfl⟩ := historicalSurjective A 2 x
  rw [(compareTwo A act).choose_spec]
  have e : (cohomologyMapAlong φ.toMonoidHom φ.continuous f 2).hom (historicalPi A 2 z) =
      historicalPi B 2 (cocyclesMapAlong φ.toMonoidHom φ.continuous f 2 z) :=
    cohomologyMapAlong_cohomologyπ φ.toMonoidHom φ.continuous f z
  rw [e,(compareTwo B act').choose_spec]
  change H2pi H B _ = H2pi H B (cocyclesMap2 G A H B φ f.hom.toAddMonoidHom
    continuous_of_discreteTopology h (twoCycles A act z))
  apply congrArg (H2pi H B)
  apply Subtype.ext
  funext u
  have he := congrFun (cochainOf_cocycleι_cocyclesMapAlong φ.toMonoidHom φ.continuous f z) ![u.1,u.2]
  rw [show (φ.toMonoidHom ∘ ![u.1,u.2]) = (![φ u.1,φ u.2] : Fin 2 → G) by funext j; fin_cases j <;> rfl] at he
  exact he
end
end PhaseThirteen

open GroundTheory.ProfCoh CategoryTheory TauCeti TauCeti.ContCohomology MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 3000000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {J : Type} {L : J → Type} [∀ j, Group (L j)] [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
  (r : ∀ j, L j →ₜ* G)
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] (act : ∀ (g : G) (x : A), g • x = A.ρ g x)
  (B : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G B] [ContinuousSMul G B] (act' : ∀ (g : G) (x : B), g • x = B.ρ g x)

include act in
theorem restrictOne (j : J) (x : cohomology A 1) :
    ptRes r A j 1 x = 0 ↔ localRestrictionOne (M:=A) (r j) ((compareOne A act).choose x) = 0 := by
  letI := restrictAction A (r j)
  letI : ContinuousSMul (L j) A := ⟨(continuous_smul (M:=G) (X:=A)).comp
    (((r j).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let T := Rep.res (r j).toMonoidHom A
  have ht : ∀ (g : L j) (x : T), g • x = T.ρ g x := fun g x => act (r j g) x
  have h := naturalOne A act T ht (r j) (𝟙 _) (fun _ _ => rfl) x
  have e : (compareOne T ht).choose (ptRes r A j 1 x) =
      localRestrictionOne (M:=A) (r j) ((compareOne A act).choose x) := h
  rw [← e, map_eq_zero_iff _ (compareOne T ht).choose.injective]

include act in
theorem kernelOne (x : cohomology A 1) :
    x ∈ ptSha r A 1 ↔ (compareOne A act).choose x ∈ shaOne r A := by
  rw [mem_ptSha, shaOne, AddSubgroup.mem_iInf,funext_iff]
  exact forall_congr' fun j => restrictOne r A act j x

def shaOneIso (ha : ∀ (g : G) (x : A), g • x = A.ρ g x) :
    ptSha r A 1 ≃+ shaOne r A where
  toFun x := ⟨_,(kernelOne r A ha x.val).mp x.property⟩
  invFun y := ⟨(compareOne A ha).choose.symm y.val,
    (kernelOne r A ha _).mpr (by rw [AddEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext ((compareOne A ha).choose.symm_apply_apply _)
  right_inv x := Subtype.ext ((compareOne A ha).choose.apply_symm_apply _)
  map_add' x y := Subtype.ext ((compareOne A ha).choose.map_add _ _)

include act act' in
theorem coeffOne (f : A ⟶ B) (w : A →+[G] B) (h : ∀ x, f.hom x = w x)
    (x : cohomology A 1) :
    (compareOne B act').choose ((cohomologyMap f 1).hom x) =
      explicitCoeff1 G A w continuous_of_discreteTopology ((compareOne A act).choose x) := by
  have hf : ∀ (u : G) (m : A), f.hom (u • m) = u • f.hom m := by
    intro u m; rw [h,h]; exact w.map_smul u m
  rw [← cohomologyMapAlong_id_eq_cohomologyMap]
  refine (naturalOne A act B act' (ContinuousMonoidHom.id G) f hf x).trans ?_
  have eq : f.hom.toAddMonoidHom = w.toAddMonoidHom := AddMonoidHom.ext h
  unfold explicitCoeff1
  congr 2

include act in
theorem restrictTwo (j : J) (x : cohomology A 2) :
    ptRes r A j 2 x = 0 ↔ localRestrictionTwo (M:=A) (r j) ((compareTwo A act).choose x) = 0 := by
  letI := restrictAction A (r j)
  letI : ContinuousSMul (L j) A := ⟨(continuous_smul (M:=G) (X:=A)).comp
    (((r j).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let T := Rep.res (r j).toMonoidHom A
  have ht : ∀ (g : L j) (x : T), g • x = T.ρ g x := fun g x => act (r j g) x
  have h := naturalTwo A act T ht (r j) (𝟙 _) (fun _ _ => rfl) x
  have e : (compareTwo T ht).choose (ptRes r A j 2 x) =
      localRestrictionTwo (M:=A) (r j) ((compareTwo A act).choose x) := h
  rw [← e, map_eq_zero_iff _ (compareTwo T ht).choose.injective]

include act in
theorem kernelTwo (x : cohomology A 2) :
    x ∈ ptSha r A 2 ↔ (compareTwo A act).choose x ∈ shaTwo r A := by
  rw [mem_ptSha, shaTwo, AddSubgroup.mem_iInf,funext_iff]
  exact forall_congr' fun j => restrictTwo r A act j x

def shaTwoIso (ha : ∀ (g : G) (x : A), g • x = A.ρ g x) :
    ptSha r A 2 ≃+ shaTwo r A where
  toFun x := ⟨_,(kernelTwo r A ha x.val).mp x.property⟩
  invFun y := ⟨(compareTwo A ha).choose.symm y.val,
    (kernelTwo r A ha _).mpr (by rw [AddEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext ((compareTwo A ha).choose.symm_apply_apply _)
  right_inv x := Subtype.ext ((compareTwo A ha).choose.apply_symm_apply _)
  map_add' x y := Subtype.ext ((compareTwo A ha).choose.map_add _ _)

include act act' in
theorem coeffTwo (f : A ⟶ B) (w : A →+[G] B) (h : ∀ x, f.hom x = w x)
    (x : cohomology A 2) :
    (compareTwo B act').choose ((cohomologyMap f 2).hom x) =
      explicitCoeff2 G A w continuous_of_discreteTopology ((compareTwo A act).choose x) := by
  have hf : ∀ (u : G) (m : A), f.hom (u • m) = u • f.hom m := by
    intro u m; rw [h,h]; exact w.map_smul u m
  rw [← cohomologyMapAlong_id_eq_cohomologyMap]
  refine (naturalTwo A act B act' (ContinuousMonoidHom.id G) f hf x).trans ?_
  have eq : f.hom.toAddMonoidHom = w.toAddMonoidHom := AddMonoidHom.ext h
  unfold explicitCoeff2
  congr 2

include act act' in
theorem shaSquareOne (f : A ⟶ B) (w : A →+[G] B) (h : ∀ x, f.hom x = w x)
    (x : ptSha r A 1) :
    ∃ y : ptSha r B 1, y.val = (cohomologyMap f 1).hom x.val ∧
      shaOneIso r B act' y = pushShaOne r w (shaOneIso r A act x) := by
  let y := pushShaOne r w (shaOneIso r A act x)
  refine ⟨(shaOneIso r B act').symm y,?_,(shaOneIso r B act').apply_symm_apply y⟩
  apply (compareOne B act').choose.injective
  exact ((compareOne B act').choose.apply_symm_apply y.val).trans (coeffOne A act B act' f w h x.val).symm

include act act' in
theorem shaSquareTwo (f : A ⟶ B) (w : A →+[G] B) (h : ∀ x, f.hom x = w x)
    (x : ptSha r A 2) :
    ∃ y : ptSha r B 2, y.val = (cohomologyMap f 2).hom x.val ∧
      shaTwoIso r B act' y = pushShaTwo r w (shaTwoIso r A act x) := by
  let y := pushShaTwo r w (shaTwoIso r A act x)
  refine ⟨(shaTwoIso r B act').symm y,?_,(shaTwoIso r B act').apply_symm_apply y⟩
  apply (compareTwo B act').choose.injective
  exact ((compareTwo B act').choose.apply_symm_apply y.val).trans (coeffTwo A act B act' f w h x.val).symm
end
end PhaseThirteen

open GroundTheory.ProfCoh CategoryTheory TauCeti MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 1800000
variable {G M W N : Type} [Group G] [AddCommGroup M] [AddCommGroup W] [AddCommGroup N]
  [DistribMulAction G M] [DistribMulAction G W] [DistribMulAction G N]

theorem bundledAction (g : G) (x : M) : g • x = (bundled G M).ρ g x := rfl

theorem bundledDiscrete [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousSMul G M] : IsDiscreteRep (bundled G M) := by
  constructor
  intro x
  exact (isOpen_discrete ({x} : Set M)).preimage (continuous_id.smul (continuous_const (y:=(x : M))))

def bundledMap (f : M →+[G] W) : bundled G M ⟶ bundled G W :=
  Rep.ofHom ⟨{ toFun := f
               map_add' := f.map_add
               map_smul' := fun r x => map_zsmul f.toAddMonoidHom r.down x },
    fun g => LinearMap.ext fun x => f.map_smul g x⟩

end
end PhaseThirteen
open GroundTheory.ProfCoh CategoryTheory TauCeti TauCeti.ContCohomology MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 220000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {J : Type} {H : J → Type} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
  [∀ j, IsTopologicalGroup (H j)] [∀ j, CompactSpace (H j)] (r : ∀ j,H j →ₜ* G) [Fintype J]

variable {A B C : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
def onKernel (f : A ⟶ B) (n : ℕ) : ptSha r A n →+ ptSha r B n :=
  AddMonoidHom.mk' (fun x => ⟨_,PhaseTwelve.shaStable r A B f x⟩)
    (fun x y => Subtype.ext (map_add (cohomologyMap f n).hom x.val y.val))

theorem kernelCompose (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) (x : ptSha r A n) :
    onKernel r (f ≫ g) n x = onKernel r g n (onKernel r f n x) := by
  apply Subtype.ext
  change (cohomologyMap (f ≫ g) n).hom x.val = _
  rw [cohomologyMap_comp]
  rfl

theorem kernelIdentity (n : ℕ) (x : ptSha r A n) : onKernel r (𝟙 A) n x = x := by
  apply Subtype.ext
  change (cohomologyMap (𝟙 A) n).hom x.val = _
  rw [cohomologyMap_id]
  rfl

def kernelIso (f : A ≅ B) (n : ℕ) : ptSha r A n ≃+ ptSha r B n where
  toFun := onKernel r f.hom n
  invFun := onKernel r f.inv n
  left_inv x := by rw [← kernelCompose,f.hom_inv_id,kernelIdentity]
  right_inv x := by rw [← kernelCompose,f.inv_hom_id,kernelIdentity]
  map_add' := map_add _

variable {M W : Type} [AddCommGroup M] [AddCommGroup W] [TopologicalSpace M] [TopologicalSpace W]
  [DiscreteTopology M] [DiscreteTopology W] [DistribMulAction G M] [DistribMulAction G W]
  [ContinuousSMul G M] [ContinuousSMul G W]
attribute [local instance] bundledDiscrete

def bundleOne (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] :
    shaOne r M ≃+ ptSha r (bundled G M) 1 :=
  (shaOneIso r (bundled G M) (fun _ _ => rfl)).symm

theorem bundleOneSquare (f : M →+[G] W) (x : shaOne r M) :
    bundleOne r W (pushShaOne r f x) =
    onKernel r (bundledMap f) 1 (bundleOne r M x) := by
  obtain ⟨y,hy,he⟩ := shaSquareOne r (bundled G M) (fun _ _ => rfl) (bundled G W)
    (fun _ _ => rfl) (bundledMap f) f (fun _ => rfl) (bundleOne r M x)
  change (bundleOne r W).symm y = pushShaOne r f ((bundleOne r M).symm (bundleOne r M x)) at he
  rw [AddEquiv.symm_apply_apply] at he
  rw [← he,AddEquiv.apply_symm_apply]
  exact Subtype.ext hy

def bundleTwo (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] :
    shaTwo r M ≃+ ptSha r (bundled G M) 2 :=
  (shaTwoIso r (bundled G M) (fun _ _ => rfl)).symm

theorem bundleTwoSquare (f : M →+[G] W) (x : shaTwo r M) :
    bundleTwo r W (pushShaTwo r f x) =
    onKernel r (bundledMap f) 2 (bundleTwo r M x) := by
  obtain ⟨y,hy,he⟩ := shaSquareTwo r (bundled G M) (fun _ _ => rfl) (bundled G W)
    (fun _ _ => rfl) (bundledMap f) f (fun _ => rfl) (bundleTwo r M x)
  change (bundleTwo r W).symm y = pushShaTwo r f ((bundleTwo r M).symm (bundleTwo r M x)) at he
  rw [AddEquiv.symm_apply_apply] at he
  rw [← he,AddEquiv.apply_symm_apply]
  exact Subtype.ext hy
end
end PhaseThirteen
#check @PhaseThirteen.compareOne
#print axioms PhaseThirteen.compareOne
#check @PhaseThirteen.compareTwo
#print axioms PhaseThirteen.compareTwo
#check @PhaseThirteen.naturalOne
#print axioms PhaseThirteen.naturalOne
#check @PhaseThirteen.naturalTwo
#print axioms PhaseThirteen.naturalTwo
#check @PhaseThirteen.shaOneIso
#print axioms PhaseThirteen.shaOneIso
#check @PhaseThirteen.shaTwoIso
#print axioms PhaseThirteen.shaTwoIso
#check @PhaseThirteen.bundleOne
#print axioms PhaseThirteen.bundleOne
#check @PhaseThirteen.bundleTwo
#print axioms PhaseThirteen.bundleTwo
#check @PhaseThirteen.bundleOneSquare
#print axioms PhaseThirteen.bundleOneSquare
#check @PhaseThirteen.bundleTwoSquare
#print axioms PhaseThirteen.bundleTwoSquare
#check @PhaseThirteen.kernelIso
#print axioms PhaseThirteen.kernelIso
