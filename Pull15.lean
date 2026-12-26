import Maps15
open TauCeti TauCeti.ContCohomology MasseyResearch
namespace PhaseFifteen
noncomputable section
set_option maxHeartbeats 1500000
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
    (d : W ≃+ Z) (hd : ∀ g x, d (a g • x) = g • d x)

def coOne : H1 G M ≃+ H1 F N :=
  explicitMap1Equiv G M F N a c continuous_of_discreteTopology continuous_of_discreteTopology hc

include sq in
theorem locOne (i : I) (x : H1 G M) :
    localRestrictionOne (M:=N) (s i) (coOne a c hc x) = 0 ↔ localRestrictionOne (M:=M) (r i) x = 0 := by
  letI := restrictAction M (r i)
  letI : ContinuousSMul (H i) M := ⟨(continuous_smul (M:=G) (X:=M)).comp (((r i).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  letI := restrictAction N (s i)
  letI : ContinuousSMul (J i) N := ⟨(continuous_smul (M:=F) (X:=N)).comp (((s i).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have ht (g : J i) (x : M) : c (b i g • x) = g • c x := by
    change c (r i (b i g) • x) = s i g • c x
    rw [← sq,hc]
  let e := coOne (b i) c ht
  have eq : localRestrictionOne (s i) (coOne a c hc x) = e (localRestrictionOne (r i) x) := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    simp only [e,coOne,explicitMap1Equiv_apply,localRestrictionOne,explicitMap1_mk]
    apply congrArg (H1pi (J i) N)
    apply Subtype.ext
    funext y
    change c (z.val (a (s i y))) = c (z.val (r i (b i y)))
    rw [sq]
  rw [eq,map_eq_zero_iff _ e.injective]

include sq in
theorem kerOne (x : H1 G M) : coOne a c hc x ∈ shaOne s N ↔ x ∈ shaOne r M := by
  simp only [shaOne,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker]
  exact forall_congr' fun i => locOne r s a b sq c hc i x

include sq in
def moveOne : shaOne r M ≃+ shaOne s N where
  toFun x := ⟨_,(kerOne r s a b sq c hc x.val).mpr x.property⟩
  invFun y := ⟨(coOne a c hc).symm y.val,(kerOne r s a b sq c hc _).mp
    (by rw [AddEquiv.apply_symm_apply];exact y.property)⟩
  left_inv x := Subtype.ext ((coOne a c hc).symm_apply_apply _)
  right_inv x := Subtype.ext ((coOne a c hc).apply_symm_apply _)
  map_add' x y := Subtype.ext ((coOne a c hc).map_add _ _)

theorem moveSquareOne (f : M →+[G] W) (g : N →+[F] Z) (h : ∀ x, d (f x) = g (c x))
    (x : shaOne r M) :
    moveOne r s a b sq d hd (pushShaOne r f x) = pushShaOne s g (moveOne r s a b sq c hc x) := by
  apply Subtype.ext
  change coOne a d hd (explicitCoeff1 G M f continuous_of_discreteTopology x.val) =
    explicitCoeff1 F N g continuous_of_discreteTopology (coOne a c hc x.val)
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective x.val
  rw [← hz]
  simp only [coOne,explicitMap1Equiv_apply,explicitCoeff1_mk,explicitMap1_mk]
  apply congrArg (H1pi F Z)
  apply Subtype.ext
  funext y
  exact h (z.val (a y))


def coTwo : H2 G M ≃+ H2 F N :=
  explicitMap2Equiv G M F N a c continuous_of_discreteTopology continuous_of_discreteTopology hc

include sq in
theorem locTwo (i : I) (x : H2 G M) :
    localRestrictionTwo (M:=N) (s i) (coTwo a c hc x) = 0 ↔ localRestrictionTwo (M:=M) (r i) x = 0 := by
  letI := restrictAction M (r i)
  letI : ContinuousSMul (H i) M := ⟨(continuous_smul (M:=G) (X:=M)).comp (((r i).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  letI := restrictAction N (s i)
  letI : ContinuousSMul (J i) N := ⟨(continuous_smul (M:=F) (X:=N)).comp (((s i).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have ht (g : J i) (x : M) : c (b i g • x) = g • c x := by
    change c (r i (b i g) • x) = s i g • c x
    rw [← sq,hc]
  let e := coTwo (b i) c ht
  have eq : localRestrictionTwo (s i) (coTwo a c hc x) = e (localRestrictionTwo (r i) x) := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    simp only [e,coTwo,explicitMap2Equiv_apply,localRestrictionTwo,explicitMap2_mk]
    apply congrArg (H2pi (J i) N)
    apply Subtype.ext
    funext y
    change c (z.val (a (s i y.1), a (s i y.2))) = c (z.val (r i (b i y.1), r i (b i y.2)))
    rw [sq,sq]
  rw [eq,map_eq_zero_iff _ e.injective]

include sq in
theorem kerTwo (x : H2 G M) : coTwo a c hc x ∈ shaTwo s N ↔ x ∈ shaTwo r M := by
  simp only [shaTwo,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker]
  exact forall_congr' fun i => locTwo r s a b sq c hc i x

include sq in
def moveTwo : shaTwo r M ≃+ shaTwo s N where
  toFun x := ⟨_,(kerTwo r s a b sq c hc x.val).mpr x.property⟩
  invFun y := ⟨(coTwo a c hc).symm y.val,(kerTwo r s a b sq c hc _).mp
    (by rw [AddEquiv.apply_symm_apply];exact y.property)⟩
  left_inv x := Subtype.ext ((coTwo a c hc).symm_apply_apply _)
  right_inv x := Subtype.ext ((coTwo a c hc).apply_symm_apply _)
  map_add' x y := Subtype.ext ((coTwo a c hc).map_add _ _)

theorem moveSquareTwo (f : M →+[G] W) (g : N →+[F] Z) (h : ∀ x, d (f x) = g (c x))
    (x : shaTwo r M) :
    moveTwo r s a b sq d hd (pushShaTwo r f x) = pushShaTwo s g (moveTwo r s a b sq c hc x) := by
  apply Subtype.ext
  change coTwo a d hd (explicitCoeff2 G M f continuous_of_discreteTopology x.val) =
    explicitCoeff2 F N g continuous_of_discreteTopology (coTwo a c hc x.val)
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective x.val
  rw [← hz]
  simp only [coTwo,explicitMap2Equiv_apply,explicitCoeff2_mk,explicitMap2_mk]
  apply congrArg (H2pi F Z)
  apply Subtype.ext
  funext y
  exact h (z.val (a y.1,a y.2))

end
end PhaseFifteen
#check @PhaseFifteen.locOne
#print axioms PhaseFifteen.locOne
#check @PhaseFifteen.locTwo
#print axioms PhaseFifteen.locTwo
#check @PhaseFifteen.moveOne
#print axioms PhaseFifteen.moveOne
#check @PhaseFifteen.moveTwo
#print axioms PhaseFifteen.moveTwo
#check @PhaseFifteen.moveSquareOne
#print axioms PhaseFifteen.moveSquareOne
#check @PhaseFifteen.moveSquareTwo
#print axioms PhaseFifteen.moveSquareTwo
