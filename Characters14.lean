import ArithmeticSha
import RealPerfect
open GroundTheory.ProfCoh CategoryTheory
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 2200000

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  (a : Z →+ X) (b : Z →+ Y) (sa : Function.Surjective a) (sb : Function.Surjective b)
  (ker : ∀ z, a z = 0 ↔ b z = 0)
include sa sb ker in
theorem quotientDiagram : ∃ e : X ≃+ Y, ∀ z,e (a z) = b z := by
  have sur := sa
  choose i hi using sur
  have eq (u v : Z) : a u = a v ↔ b u = b v := by
    simpa only [map_sub,sub_eq_zero] using ker (u-v)
  let f := AddMonoidHom.mk' (fun x => b (i x)) (by
    intro x y
    rw [← map_add]
    exact (eq _ _).mp (by rw [map_add,hi,hi,hi]))
  have h (z) : f (a z) = b z := (eq _ _).mp (hi _)
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩,h⟩
  · intro x y
    obtain ⟨u,rfl⟩ := sa x
    obtain ⟨v,rfl⟩ := sa y
    rw [h,h]
    exact (eq u v).mpr
  · intro y
    obtain ⟨u,rfl⟩ := sb y
    exact ⟨a u,h u⟩
variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A]
def historicalPi (i : ℕ) : cocycles A i →+ cohomology A i :=
  (cohomologyπ A i).hom.toAddMonoidHom
end
end PhaseThirteen
namespace MasseyResearch
variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
def scalarChars : Submodule (ZMod p) (G → ZMod p) where
  carrier := {x | Continuous x ∧ ∀ g h, x (g*h)=x g+x h}
  zero_mem' := ⟨continuous_const,by simp⟩
  add_mem' := by rintro a b ⟨ha,la⟩ ⟨hb,lb⟩;exact ⟨ha.add hb,fun g h => by simp only [Pi.add_apply,la,lb];abel⟩
  smul_mem' := by rintro c a ⟨ha,la⟩;exact ⟨continuous_const.mul ha,fun g h => by simp [la,mul_add]⟩

variable {p G}
def evalChar (g : G) : scalarChars p G →ₗ[ZMod p] ZMod p :=
  (LinearMap.proj g).comp (scalarChars p G).subtype

def pullChar {H : Type} [Group H] [TopologicalSpace H] (φ : H →ₜ* G) :
    scalarChars p G →ₗ[ZMod p] scalarChars p H where
  toFun x := ⟨x.val ∘ φ,x.property.1.comp φ.continuous,by intro g h; simp only [Function.comp_apply,map_mul,x.property.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end MasseyResearch
open MasseyResearch
namespace PhaseFourteen
noncomputable section
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]
    (a : A ≃+ ZMod p) (triv : ∀ (g : G) (x : A), A.ρ g x = x)

theorem projectionOnto : Function.Surjective (PhaseThirteen.historicalPi A 1) :=
  (ModuleCat.epi_iff_surjective ((cochainsComplex A).homologyπ 1)).mp inferInstance

def charsOfCycles (h : ∀ (g : G) (x : A), A.ρ g x = x) : cocycles A 1 →+ scalarChars p G :=
  AddMonoidHom.mk' (fun z => ⟨fun g => a (cochainOf A (cocycleι A 1 z) ![g]),by
    have hc : Continuous (fun g : G => (![g] : Fin 1 → G)) :=
      continuous_pi fun i => by fin_cases i;exact continuous_id
    exact ((isLocallyConstant_cochainOf (A:=A) (cocycleι A 1 z)).comp a |>.continuous).comp hc,
    by
      intro g k
      have eq := OrderTwo.cocycle_one A z g k
      rw [h] at eq
      rw [← map_add]
      apply congrArg a
      exact sub_eq_zero.mp (by rw [← neg_eq_zero];convert eq using 1;abel)⟩)
    (by
      intro x y
      apply Subtype.ext
      funext g
      change a (cochainOf A (cocycleι A 1 (x+y)) ![g]) = _
      rw [map_add];exact map_add a _ _)

include triv in
theorem charsOnto : Function.Surjective (charsOfCycles A a triv) := by
  intro b
  let f := fun v : Fin 1 → G => a.symm (b.val (v 0))
  have lc : IsLocallyConstant f :=
    ((IsLocallyConstant.iff_continuous _).mpr (b.property.1.comp (continuous_apply (0 : Fin 1)))).comp a.symm
  let w := mkCochain A f lc
  have hz : ((cochainsComplex A).d 1 2).hom w = 0 := by
    apply cochainOf_injective (A:=A)
    funext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,OrderTwo.cochainOf_d_one,triv]
    change a.symm (b.val (v 1)) - a.symm (b.val (v 0 * v 1)) + a.symm (b.val (v 0)) = 0
    rw [b.property.2,map_add];abel
  refine ⟨(cochainsComplex A).cyclesMk w 2 (by simp) hz,?_⟩
  apply Subtype.ext
  funext g
  have he := congrArg (fun t => a (cochainOf A t ![g])) ((cochainsComplex A).i_cyclesMk _ 2 (by simp) hz)
  exact he.trans (a.apply_symm_apply _)

include triv in
theorem charsBoundaries (z : cocycles A 1) :
    PhaseThirteen.historicalPi A 1 z = 0 ↔ charsOfCycles A a triv z = 0 := by
  change ((cochainsComplex A).homologyπ 1).hom z = 0 ↔ _
  rw [homologyπ_eq_zero_iff,CochainComplex.prev_nat_succ]
  constructor
  · rintro ⟨w,hw⟩
    apply Subtype.ext
    funext g
    have h := congrArg (fun c => cochainOf A c ![g]) hw
    rw [OrderTwo.cochainOf_d_zero,triv,sub_self] at h
    change a (cochainOf A (cocycleι A 1 z) ![g]) = 0
    exact (congrArg a h.symm).trans (map_zero a)
  · intro h
    refine ⟨0,?_⟩
    rw [map_zero]
    apply cochainOf_injective (A:=A)
    funext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [hv]
    apply a.injective
    change a 0 = _
    rw [map_zero]
    exact (congrFun (congrArg Subtype.val h) (v 0)).symm

include triv in
theorem charComparison : ∃ b : cohomology A 1 ≃+ scalarChars p G, ∀ z,
    b (PhaseThirteen.historicalPi A 1 z) = charsOfCycles A a triv z :=
  PhaseThirteen.quotientDiagram _ _ (projectionOnto A)
    (charsOnto A a triv) (charsBoundaries A a triv)

include triv in
theorem characterSquare {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (r : H →ₜ* G) (x : cohomology A 1) :
    (charComparison (Rep.res r.toMonoidHom A) a (fun g => triv (r g))).choose
      ((cohomologyMapAlong r.toMonoidHom r.continuous (𝟙 (Rep.res r.toMonoidHom A)) 1).hom x) =
    pullChar r ((charComparison A a triv).choose x) := by
  obtain ⟨z,rfl⟩ := projectionOnto A x
  let f := 𝟙 (Rep.res r.toMonoidHom A)
  have eq : (cohomologyMapAlong r.toMonoidHom r.continuous f 1).hom (PhaseThirteen.historicalPi A 1 z) =
      PhaseThirteen.historicalPi _ 1 (cocyclesMapAlong r.toMonoidHom r.continuous f 1 z) :=
    cohomologyMapAlong_cohomologyπ r.toMonoidHom r.continuous f z
  rw [eq,(charComparison (Rep.res r.toMonoidHom A) a (fun g => triv (r g))).choose_spec,(charComparison A a triv).choose_spec]
  apply Subtype.ext
  funext g
  have he := congrFun (cochainOf_cocycleι_cocyclesMapAlong r.toMonoidHom r.continuous f z) ![g]
  rw [show (r.toMonoidHom ∘ ![g]) = (![r g] : Fin 1 → G) by funext j;fin_cases j;rfl] at he
  exact congrArg a he
end
end PhaseFourteen
namespace MasseyResearch
noncomputable section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
abbrev rootModule := Additive (rootsOfUnity p F)
end
section
variable (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
def hasRoots := ∃ ζ : K, IsPrimitiveRoot ζ p
end
end MasseyResearch
namespace PhaseThirteen
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime]

def rootCoordinates (h : hasRoots K p) (L : Type) [Field L] [Algebra K L] :
    ZMod p ≃+ rootModule p L := by
  let a := h.choose_spec.map_of_injective (algebraMap K L).injective
  have b : IsPrimitiveRoot a.toRootsOfUnity.val p := IsPrimitiveRoot.coe_units_iff.mp a
  unfold rootModule
  rw [← b.zpowers_eq]
  exact b.zmodEquivZPowers

theorem trivialOnBaseRoots (h : hasRoots K p) (σ : Gal(L/K)) (x : rootsOfUnity p L) :
    restrictRootsOfUnity σ p x = x := by
  let a := h.choose_spec.map_of_injective (algebraMap K L).injective
  have b : IsPrimitiveRoot a.toRootsOfUnity.val p := IsPrimitiveRoot.coe_units_iff.mp a
  have hx : x.val ∈ Subgroup.zpowers a.toRootsOfUnity.val :=
    (congrArg (fun H : Subgroup Lˣ => x.val ∈ H) b.zpowers_eq).mpr x.property
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hx
  apply Subtype.ext
  change Units.map σ.toMonoidHom x.val = x.val
  rw [← hm,map_zpow]
  have k : Units.map σ.toMonoidHom a.toRootsOfUnity.val = a.toRootsOfUnity.val :=
    Units.ext (σ.commutes h.choose)
  rw [k]

variable (K L p) in
@[instance_reducible]
def rootsAction : DistribMulAction Gal(L/K) (rootModule p L) where
  smul σ x := Additive.ofMul (restrictRootsOfUnity σ p x.toMul)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add σ x y := congrArg Additive.ofMul (map_mul _ _ _)
  smul_zero σ := congrArg Additive.ofMul (map_one _)
abbrev bundled (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M] :
    Rep.{0} (ULift.{0} ℤ) G :=
  Rep.of (intRep.{0} (V:=M)
    { toFun := fun g => DistribSMul.toAddMonoidHom M g
      map_one' := by ext x; exact one_smul G x
      map_mul' := by intro g h; ext x; exact mul_smul g h x })
end
end PhaseThirteen
open GroundTheory.Global IsDedekindDomain NumberField
open PhaseThirteen
namespace PhaseFourteen
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance 2000] Rep.hV2
attribute [local instance] PhaseThirteen.rootsAction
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

include cover parity in
theorem bundledSha : PhaseThirteen.shaData φ (bundled G (rootModule p L)) p :=
  concreteSha S e cover parity

theorem rootsFixed (h : hasRoots K.1 p) (g : G) (x : D) : (D).ρ g x = x :=
  congrArg Additive.ofMul (trivialOnBaseRoots h g (show rootModule p L from x).toMul)

theorem dualFixed (h : hasRoots K.1 p) (g : G) (x : B) : (B).ρ g x = x := by
  apply (bijective_zmodDualHom p D (nsmul_gsRoots S p)).1
  rw [Rep.hom_comm_apply,rootsFixed S h]

def dualScalar (h : hasRoots K.1 p) : B ≃+ ZMod p :=
  (AddEquiv.ofBijective (zmodDualHom p D).hom.toAddMonoidHom
    (bijective_zmodDualHom p D (nsmul_gsRoots S p))).trans (rootCoordinates h L).symm

local instance : IsDiscreteRep B := isDiscreteRep_dualRep D M
local instance (v : S) : IsDiscreteRep (Rep.res ((φ) v).toMonoidHom B) :=
  isDiscreteRep_res_dualRep_of_finite D M ((φ) v)

include cover parity in
theorem finiteCharacterImage (h : hasRoots K.1 p)
    (x : ∀ v, cohomology (Rep.res ((φ) v).toMonoidHom M) 1) :
    (∀ y : scalarChars p G, ∑ v, ptLocalPairing φ D M I₀ v (show 1+1=2 from rfl) (x v)
      ((charComparison (Rep.res ((φ) v).toMonoidHom B) (dualScalar S h)
        (fun g => dualFixed S h ((φ) v g))).choose.symm (pullChar ((φ) v) y)) = 0) →
    ∃ z : scalarChars p G, ∀ v, pullChar ((φ) v) z =
      (charComparison (Rep.res ((φ) v).toMonoidHom M) (AddEquiv.ulift : ULift.{0} (ZMod p) ≃+ ZMod p)
        (fun _ _ => rfl)).choose (x v) := by
  let a : M ≃+ ZMod p := AddEquiv.ulift
  let ha : ∀ g (x : M), (M).ρ g x = x := fun _ _ => rfl
  let b := dualScalar S h
  let hb := dualFixed S h
  have sq (v : S) (y : cohomology B 1) :
      (charComparison (Rep.res ((φ) v).toMonoidHom B) b (fun g => hb ((φ) v g))).choose.symm
        (pullChar ((φ) v) ((charComparison B b hb).choose y)) = ptRes φ B v 1 y :=
    (AddEquiv.symm_apply_eq _).mpr (characterSquare B b hb ((φ) v) y).symm
  have main := finiteImage S e cover parity M (nsmul_zmodRep_eq_zero _ p) x
  intro ann
  have lift : ∃ z : cohomology M 1, (ptGlobalToLocal φ M 1).hom z = x := by
    apply main.mp
    intro y
    refine Eq.trans ?_ (ann ((charComparison B b hb).choose y))
    apply Finset.sum_congr rfl
    intro v _
    exact congrArg (ptLocalPairing φ D M I₀ v (show 1+1=2 from rfl) (x v)) (sq v y).symm
  refine ⟨(charComparison M a ha).choose lift.choose,fun v => ?_⟩
  exact (characterSquare M a ha ((φ) v) lift.choose).symm.trans
    (congrArg (charComparison (Rep.res ((φ) v).toMonoidHom M) a (fun g => ha ((φ) v g))).choose
      (congrFun lift.choose_spec v))
end
end PhaseFourteen
#check @MasseyResearch.scalarChars
#print axioms MasseyResearch.scalarChars
#check @MasseyResearch.pullChar
#print axioms MasseyResearch.pullChar
#check @PhaseThirteen.quotientDiagram
#print axioms PhaseThirteen.quotientDiagram
#check @PhaseThirteen.historicalPi
#print axioms PhaseThirteen.historicalPi
#check @PhaseFourteen.projectionOnto
#print axioms PhaseFourteen.projectionOnto
#check @PhaseFourteen.charsOfCycles
#print axioms PhaseFourteen.charsOfCycles
#check @PhaseFourteen.charsOnto
#print axioms PhaseFourteen.charsOnto
#check @PhaseFourteen.charsBoundaries
#print axioms PhaseFourteen.charsBoundaries
#check @PhaseFourteen.charComparison
#print axioms PhaseFourteen.charComparison
#check @PhaseFourteen.characterSquare
#print axioms PhaseFourteen.characterSquare
#check @MasseyResearch.rootModule
#print axioms MasseyResearch.rootModule
#check @MasseyResearch.hasRoots
#print axioms MasseyResearch.hasRoots
#check @PhaseThirteen.rootsAction
#print axioms PhaseThirteen.rootsAction
#check @PhaseThirteen.rootCoordinates
#print axioms PhaseThirteen.rootCoordinates
#check @PhaseThirteen.trivialOnBaseRoots
#print axioms PhaseThirteen.trivialOnBaseRoots
#check @PhaseThirteen.bundled
#print axioms PhaseThirteen.bundled
#check @PhaseFourteen.bundledSha
#print axioms PhaseFourteen.bundledSha
#check @PhaseFourteen.rootsFixed
#print axioms PhaseFourteen.rootsFixed
#check @PhaseFourteen.dualFixed
#print axioms PhaseFourteen.dualFixed
#check @PhaseFourteen.dualScalar
#print axioms PhaseFourteen.dualScalar
#check @PhaseFourteen.finiteCharacterImage
#print axioms PhaseFourteen.finiteCharacterImage
