import Tame17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.LocalField GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger ValuativeRel
namespace PhaseSeventeen
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
noncomputable def degreeMap : TauCeti.AbsoluteGaloisGroup K →ₜ* Multiplicative ℤ̂ :=
  ⟨unramifiedDegree K (SeparableClosure K),continuous_unramifiedDegree⟩
theorem degreeSurj : Function.Surjective (degreeMap K) := unramifiedDegree_surjective
noncomputable def frob := Function.surjInv (degreeSurj K) (Multiplicative.ofAdd (1 : ℤ̂))
theorem degreeFrob : degreeMap K (frob K) = Multiplicative.ofAdd (1 : ℤ̂) :=
  Function.surjInv_eq (degreeSurj K) _
theorem frobTest {p : ℕ} [Fact p.Prime] (x : MasseyResearch.scalarChars p (TauCeti.AbsoluteGaloisGroup K))
    (kill : inertia K ≤ (MasseyResearch.charHom x).ker) (z : x.val (frob K)=0) : x=0 := by
  let q := degreeMap K
  have quot : Topology.IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous (degreeSurj K)
  have e : q.ker=inertia K := ker_unramifiedDegree
  obtain ⟨b,hb⟩ := MasseyResearch.pullCharRange q quot x (e.le.trans kill)
  subst x
  have zero : MasseyResearch.charHom b (Multiplicative.ofAdd (1 : ℤ̂))=1 := by
    rw [← degreeFrob K]
    exact z
  have le := Subgroup.zpowers_le.mpr (show Multiplicative.ofAdd (1 : ℤ̂) ∈ (MasseyResearch.charHom b).ker from zero)
  apply Subtype.ext;funext g
  exact closure_minimal (s:=(Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ̂)) : Set (Multiplicative ℤ̂)))
    (t:=((MasseyResearch.charHom b).ker : Set (Multiplicative ℤ̂))) le
    (isClosed_singleton.preimage (MasseyResearch.charHom b).continuous) (dense_zpowers_ofAdd_one (q g))
end PhaseSeventeen
open PhaseSeventeen

open TauCeti TauCeti.RestrictedRamification
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
variable (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
noncomputable def frobeniusValue (B : Set (Places K)) (v : Places K) (a : globalChars p K B) : ZMod p :=
  (charLoc τ B v a).val (frob (v.adicCompletion K))

theorem locZeroIffFrobenius (B : Set (Places K)) (v : Places K) (outside : v∉B) (a : globalChars p K B) :
    charLoc τ B v a=0 ↔ frobeniusValue τ B v a=0 := by
  constructor
  · intro eq
    unfold frobeniusValue
    rw [eq];rfl
  intro hz
  apply frobTest (v.adicCompletion K) _ _ hz
  intro g hg
  change charHom a (localToGaloisGroupS K B v (τ v) g)=1
  rw [localToGaloisGroupS_eq_one_of_mem_inertia K outside _ hg,map_one]

def conditionDOne (S : Set (Places K)) (B : Finset (Places K)) :=
  ∀ a b : globalChars p K B, a≠0 → b≠0 →
    {v : Places K | v∈S ∧ v∉B ∧ frobeniusValue τ B v a≠0 ∧ frobeniusValue τ B v b≠0}.Infinite

def conditionDTwo (S : Set (Places K)) (B : Finset (Places K)) :=
  ∀ a x : globalChars p K B, a≠0 → x ∉ Submodule.span (ZMod p) {a} →
    {v : Places K | v∈S ∧ v∉B ∧ frobeniusValue τ B v a=0 ∧ frobeniusValue τ B v x≠0}.Infinite

theorem dOneLocalization (S : Set (Places K)) (B : Finset (Places K)) :
    conditionDOne (p:=p) τ S B ↔ localDOne (p:=p) τ S B := by
  unfold conditionDOne localDOne
  apply forall_congr';intro a;apply forall_congr';intro b
  apply imp_congr_right;intro _;apply imp_congr_right;intro _
  apply iff_of_eq;congr 1;ext v
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  by_cases h : v ∈ B
  · simp [h]
  · simp [h,locZeroIffFrobenius τ (↑B) v h]

theorem dTwoLocalization (S : Set (Places K)) (B : Finset (Places K)) :
    conditionDTwo (p:=p) τ S B ↔ localDTwo (p:=p) τ S B := by
  unfold conditionDTwo localDTwo
  apply forall_congr';intro a;apply forall_congr';intro x
  apply imp_congr_right;intro _;apply imp_congr_right;intro _
  apply iff_of_eq;congr 1;ext v
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  by_cases h : v ∈ B
  · simp [h]
  · simp [h,locZeroIffFrobenius τ (↑B) v h]
end MasseyResearch



#check @PhaseSeventeen.degreeFrob
#print axioms PhaseSeventeen.degreeFrob
#check @MasseyResearch.locZeroIffFrobenius
#print axioms MasseyResearch.locZeroIffFrobenius
#check @MasseyResearch.dOneLocalization
#print axioms MasseyResearch.dOneLocalization
#check @MasseyResearch.dTwoLocalization
#print axioms MasseyResearch.dTwoLocalization
#check @PhaseSeventeen.frobTest
#print axioms PhaseSeventeen.frobTest
