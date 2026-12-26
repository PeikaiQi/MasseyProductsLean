import Prepare17
import Common17
import Frobenius17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.Global NumberField TauCeti TauCeti.RestrictedRamification MasseyResearch PhaseSixteen
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
def rankTwoConditions (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (Places K)) :=
  ∀ B : Finset (Places K), primesOverP K p ⊆ B → ↑B ⊆ S →
    conditionDOne (p:=p) τ S B ∧ conditionDTwo (p:=p) τ S B
def quantitativeStatement [DecidableEq (Places K)]
    (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (Places K)) := hasRoots K p → ↑(primesOverP K p) ⊆ S →
    rankTwoConditions (p:=p) τ S → ∀ B : Finset (Places K), primesOverP K p ⊆ B → ↑B ⊆ S →
    uniformConclusion (p:=p) B S
variable [DecidableEq (Places K)]
theorem growthOverFinset (B : Finset (Places K)) (S : Set (Places K)) (base : (B : Set _) ⊆ S)
    (one : ∀ (X : Finset (Places K)) q, B ⊆ X → (X : Set _) ⊆ S → q∈S → q∉X →
      dimChars p K (insert q X) ≤ dimChars p K X +1) (A : Finset (Places K)) (inside : (A : Set _) ⊆ S) :
    dimChars p K (B∪A) ≤ dimChars p K B + A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert q A fresh ih =>
    have hA : (A : Set _) ⊆ S := fun v hv => inside (Finset.mem_insert_of_mem hv)
    have hq : q∈S := inside (Finset.mem_insert_self _ _)
    have h := ih hA
    rw [Finset.union_insert,Finset.card_insert_of_notMem fresh]
    by_cases mem : q∈B∪A
    · rw [Finset.insert_eq_of_mem mem];omega
    · have z := one (B∪A) q Finset.subset_union_left
          (fun v hv => (Finset.mem_union.mp hv).elim (fun g => base g) (fun g => hA g)) hq mem
      omega
end MasseyResearch

namespace PhaseSeventeen
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)]
    (e : placeEmbeddings K.1) (par : Odd p ∨ IsTotallyComplex K.1) (S : Set (Places K.1))
include par in
theorem quantitativeAdmissible (roots : hasRoots K.1 p) (B : Finset (Places K.1))
    (above : primesOverP K.1 p ⊆ B) (base : ↑B ⊆ S)
    (d2 : conditionDTwo (p:=p) (fun v => e (.inl v)) S B)
    (d1 : ∀ U : Finset (Places K.1), B ⊆ U → ↑U ⊆ S → conditionDOne (p:=p) (fun v => e (.inl v)) S U) :
    fixedBound p B S := by
  classical
  haveI : ∀ U : Finset (Places K.1), FiniteDimensional (ZMod p) (globalChars p K.1 U) := by
    intro U
    haveI := finiteGlobalCharacters K p U
    exact Module.Finite.of_finite
  let τ := fun v : Places K.1 => e (.inl v)
  have one (X : Finset (Places K.1)) (q : Places K.1) (inc : B ⊆ X) (_ : (X : Set _) ⊆ S) (_ : q∈S)
      (fresh : q∉X) : dimChars p K.1 (insert q X) ≤ dimChars p K.1 X +1 :=
    arithmeticTameGrowth X q (fun hp => fresh (inc (above ((mem_primesOverP K.1 p q).mpr hp)))) (τ q)
  intro a
  by_cases nz : a = 0
  · subst a
    exact ⟨B,Finset.Subset.refl _,base,by simp,fun n hn xs z => zeroStage hn xs z⟩
  obtain ⟨U,inc,sub,bound,sel⟩ := fixedDetectionSets τ B S base a nz ((dTwoLocalization τ S B).mp d2)
    (fun X h s => (dOneLocalization τ S X).mp (d1 X h s)) (fun A q hA hq => by
      have h := growthOverFinset B S base one (insert q A)
        (fun v hv => (Finset.mem_insert.mp hv).elim (fun eq => eq ▸ hq) (fun h => hA h))
      rw [Finset.union_insert] at h
      have hc := Finset.card_insert_le q A
      unfold dimChars at h
      omega)
  exact ⟨U,inc,sub,bound,buildSelectedPreparation e par roots B above S a U inc sel⟩

include par in
theorem remark95 (roots : hasRoots K.1 p)
    (rank : rankTwoConditions (p:=p) (fun v => e (.inl v)) S)
    (B : Finset (Places K.1)) (above : primesOverP K.1 p ⊆ B) (base : ↑B ⊆ S) :
    fixedBound p B S ∧ boundedCommon p B S := by
  have h := quantitativeAdmissible e par S roots B above base (rank B above base).2
    (fun U inc u => (rank U (above.trans inc) u).1)
  haveI := finiteGlobalCharacters K p B
  exact ⟨h,projectiveCommon base h⟩

include par in
theorem manuscriptQuantitative : quantitativeStatement (p:=p) (fun v => e (.inl v)) S := by
  intro roots _ rank B above base
  obtain ⟨fixed,T,bt,ts,_,ok⟩ := remark95 e par S roots rank B above base
  choose U hu using fixed
  exact ⟨U,hu,T,bt,ts,ok⟩
end PhaseSeventeen
#check @MasseyResearch.rankTwoConditions
#print axioms MasseyResearch.rankTwoConditions
#check @MasseyResearch.quantitativeStatement
#print axioms MasseyResearch.quantitativeStatement
#check @MasseyResearch.growthOverFinset
#print axioms MasseyResearch.growthOverFinset
#check @PhaseSeventeen.quantitativeAdmissible
#print axioms PhaseSeventeen.quantitativeAdmissible
#check @PhaseSeventeen.remark95
#print axioms PhaseSeventeen.remark95
#check @PhaseSeventeen.manuscriptQuantitative
#print axioms PhaseSeventeen.manuscriptQuantitative
