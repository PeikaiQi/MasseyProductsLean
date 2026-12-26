import Cup16
open GroundTheory.ProfCoh CategoryTheory PhaseThirteen PhaseFourteen MasseyResearch TauCeti TauCeti.ContCohomology
open scoped ValuativeRel
namespace MasseyResearch
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)] (e : placeEmbeddings K)
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
def finitePlaceScalarDuality := ∀ v : Places K,
    ((∃ ζ : v.adicCompletion K,IsPrimitiveRoot ζ p) → localTateCup (AbsoluteGaloisGroup (v.adicCompletion K)) p) ∧
    (¬ (∃ ζ : v.adicCompletion K,IsPrimitiveRoot ζ p) → ∀ z : H2 (AbsoluteGaloisGroup (v.adicCompletion K)) (ZMod p),z=0)
end
end MasseyResearch

open GroundTheory.ProfCoh CategoryTheory PhaseThirteen PhaseFourteen MasseyResearch TauCeti TauCeti.ContCohomology
namespace PhaseSixteen
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 95000
set_option quotPrecheck false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
attribute [local instance] scalarAct scalarCont

variable (F : Type) [Field F]
local notation "L" => SeparableClosure F
local notation "D" => galRootsOfUnity.{0} F L p
attribute [local instance 2000] Rep.hV2
theorem fixedRoots (no : ¬ ∃ ζ : F, IsPrimitiveRoot ζ p) (x : (D).ρ.invariants) : x = 0 := by
  let z : rootsOfUnity p L := (show Additive (rootsOfUnity p L) from x.val).toMul
  have fix (g : Gal(L/F)) : g (z.val : L) = z.val := by
    have hx := x.property g
    exact congrArg (fun y : Additive (rootsOfUnity p L) => (y.toMul.val : L)) hx
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=F) _).mpr fix
  have pow : a^p = 1 := by
    apply (algebraMap F L).injective
    rw [map_pow,ha,map_one]
    exact congrArg (fun u : Lˣ => (u : L)) (show z.val ^ p = 1 from z.property)
  have h : a = 1 := by
    by_contra h
    exact no ⟨a,isPrimitiveRoot_of_mem_nthRootsFinset (Fact.out : p.Prime)
      ((Polynomial.mem_nthRootsFinset (Fact.out : p.Prime).pos (1 : F)).mpr pow) h⟩
  apply Subtype.ext
  change Additive.ofMul z = Additive.ofMul (1 : rootsOfUnity p L)
  apply congrArg Additive.ofMul
  apply Subtype.ext
  apply Units.ext
  exact ha.symm.trans (by rw [h,map_one];rfl)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem fieldDichotomy (hp : (p : F) ≠ 0) :
    ((∃ ζ : F, IsPrimitiveRoot ζ p) → localTateCup (AbsoluteGaloisGroup F) p) ∧
    (¬(∃ ζ : F, IsPrimitiveRoot ζ p) → ∀ z : H2 (AbsoluteGaloisGroup F) (ZMod p), z = 0) := by
  let hd := localDualityHypotheses (Ksep:=L) hp
  have kill : ∀ x : D, p • x = 0 := nsmul_eq_zero_of_nonempty_addEquiv hd.nonempty_addEquiv
  constructor
  · intro roots
    refine scalarCup D kill ((rootCoordinates (K:=F) (p:=p) roots L).symm) ?_ hd
    intro g x
    exact congrArg Additive.ofMul (trivialOnBaseRoots (K:=F) (p:=p) roots g
      (show Additive (rootsOfUnity p L) from x).toMul)
  · exact fun no => scalarZero D kill hd (fixedRoots F no)

variable {K : Type} [Field K] [NumberField K]
theorem finiteScalar : finitePlaceScalarDuality (K:=K) (p:=p) := by
  intro v
  exact fieldDichotomy (v.adicCompletion K) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

theorem finiteCup (v : Places K) :
    localTateCup (AbsoluteGaloisGroup (v.adicCompletion K)) p := by
  by_cases roots : ∃ ζ : v.adicCompletion K, IsPrimitiveRoot ζ p
  · exact (finiteScalar (p:=p) v).1 roots
  intro a _ z side
  have h := (finiteScalar (p:=p) v).2 roots (H2pi _ _ z)
  obtain ⟨b,cb,hb⟩ := mem_B2_iff'.mp (H2pi_eq_zero_iff.mp h)
  refine ⟨0,b,cb,fun g h => ?_⟩
  have eq : b h - b (g*h) + b g = z.val (g,h) := hb g h
  cases side <;> simp [eq]
end
end PhaseSixteen
#check @MasseyResearch.finitePlaceScalarDuality
#print axioms MasseyResearch.finitePlaceScalarDuality
#check @PhaseSixteen.fixedRoots
#print axioms PhaseSixteen.fixedRoots
#check @PhaseSixteen.fieldDichotomy
#print axioms PhaseSixteen.fieldDichotomy
#check @PhaseSixteen.finiteScalar
#print axioms PhaseSixteen.finiteScalar
#check @PhaseSixteen.finiteCup
#print axioms PhaseSixteen.finiteCup
