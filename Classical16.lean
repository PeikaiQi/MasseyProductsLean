import Field16
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open PhaseThirteen PhaseSixteen
namespace MasseyResearch
noncomputable section
attribute [local instance] scalarAct scalarCont
set_option maxHeartbeats 1200000
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem twoElementTateCup (size : Nat.card G=2) : localTateCup G 2 := by
  intro a nz z right
  obtain ⟨u,hn⟩ : ∃ g, a.val g ≠ 0 := by
    by_contra! h
    exact nz (Subtype.ext (funext h))
  have hu : a.val u = 1 := by
    generalize a.val u = t at hn ⊢
    fin_cases t <;> first | rfl | exact (hn rfl).elim
  have atOne : a.val 1=0 := by
    have t := a.property.2 1 1
    rw [one_mul] at t
    exact (add_left_cancel ((add_zero _).trans t)).symm
  have un : u≠1 := fun e => zero_ne_one (atOne.symm.trans ((congrArg a.val e).symm.trans hu))
  have all (g : G) : g=1 ∨ g=u := by
    by_cases g1 : g=1;exact Or.inl g1
    obtain ⟨t,_,unique⟩ := (Nat.card_eq_two_iff' (1:G)).mp size
    exact Or.inr ((unique g g1).trans (unique u un).symm)
  let c := z.val (u,u)-z.val (1,1)
  refine ⟨c • a,fun _ => z.val (1,1),continuous_const,?_⟩
  intro g h
  have co (x y w : G) :
      z.val (y,w) - z.val (x*y,w) + z.val (x,y*w) - z.val (x,y) = 0 :=
    congrFun (show d2 G (ZMod 2) z.val = 0 from z.property.2) (x,y,w)
  have left (x : G) : z.val (1,x) = z.val (1,1) := by
    simpa [sub_eq_zero] using co 1 1 x
  have rit (x : G) : z.val (x,1) = z.val (1,1) := by
    simpa [sub_eq_zero] using congrArg Neg.neg (co x 1 1)
  change z.val (g,h)=(if right then c*a.val g*a.val h else a.val g*(c*a.val h))+(z.val (1,1)-z.val (1,1)+z.val (1,1))
  rcases all g with rfl|rfl <;> rcases all h with rfl|rfl <;> cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true,hu,atOne,mul_one,one_mul,mul_zero,zero_mul,sub_self,zero_add,c,sub_add_cancel] <;> first | rfl | apply left | apply rit
end
end MasseyResearch

open GroundTheory.Global NumberField MasseyResearch
namespace MasseyResearch
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
theorem archimedeanScalarCup (v : InfinitePlace K) :
    localTateCup (AbsoluteGaloisGroup v.Completion) p := by
  classical
  rcases v.isReal_or_isComplex with hr|hc
  · by_cases hp : p=2
    · subst p
      exact twoElementTateCup _ (realPlaceOrder v hr)
    intro a ha
    exact (ha (oddRealCharacters v hr hp a)).elim
  intro a ha
  exact (ha (complexCharacters v hc a)).elim

theorem allCup (v : allPlaces K) : localTateCup (AbsoluteGaloisGroup (placeField K v)) p := by
  cases v with
  | inl v => exact finiteCup v
  | inr v => exact archimedeanScalarCup v
variable [DecidableEq (Places K)]
attribute [local instance] scalarAct scalarCont
variable (e : placeEmbeddings K) (S : Set (Places K))
/-- Classical finite-set arithmetic at finite stages containing the primes above p,
using the scalar dual identified by the Part II primitive root. -/
def classicalPartTwo :=
  (∀ j : allPlaces K, localTateCup (AbsoluteGaloisGroup (placeField K j)) p) ∧
  (∀ B A : Finset (Places K), primesOverP K p ⊆ B → Disjoint B A → finiteOrthogonality (p:=p) e B A) ∧
  ∀ V : Finset (Places K), primesOverP K p ⊆ V →
    scalarGlobalPairing (p:=p) e (↑V) ∧
    ∀ n (hn : 3≤n) (χ : Fin n → GalS K V → ZMod p) (D : DefiningSystem (GalS K V) (ZMod p) n χ),
      prefixGlobalPairing e (↑V) D hn
end
end MasseyResearch

namespace PhaseSixteen
open PhaseFifteen
theorem classicalAt {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)]
    (e : placeEmbeddings K.1) (par : Odd p ∨ IsTotallyComplex K.1) (h : hasRoots K.1 p) :
    classicalPartTwo (p:=p) e := ⟨allCup,ordinaryInputs e par h⟩
end PhaseSixteen
#check @MasseyResearch.twoElementTateCup
#print axioms MasseyResearch.twoElementTateCup
#check @MasseyResearch.archimedeanScalarCup
#print axioms MasseyResearch.archimedeanScalarCup
#check @MasseyResearch.allCup
#print axioms MasseyResearch.allCup
#check @MasseyResearch.classicalPartTwo
#print axioms MasseyResearch.classicalPartTwo
#check @PhaseSixteen.classicalAt
#print axioms PhaseSixteen.classicalAt
