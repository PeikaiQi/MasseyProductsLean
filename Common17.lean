import Scale17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification MasseyResearch
namespace PhaseSixteen
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [Field K] [NumberField K] [DecidableEq (Places K)] {B U : Finset (Places K)}
theorem tower17 {A B C : Set (Places K)} (h : A ⊆ B) (i : B ⊆ C) (x : GalS K C) :
    transition K (h.trans i) x = transition K h (transition K i x) := by
  obtain ⟨g,rfl⟩ := (restrictionQuotient K C).surjective x
  rw [transitionSpec,transitionSpec,transitionSpec]

theorem pullZero17 {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] {n : ℕ} (hn : 2 ≤ n)
    (ys : Fin n → scalarChars p G) (r : L →ₜ* G) (ok : MasseyContainsZero (fun j => (ys j).val)) :
    MasseyContainsZero (fun j g => (ys j).val (r g)) := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨D,f,cf,hf⟩ := ok
  refine ⟨restrictSystem ys D r,f ∘ r,cf.comp r.continuous,fun g t => ?_⟩
  simp only [Function.comp_apply,map_mul]
  exact hf (r g) (r t)

theorem extendStages {T : Finset (Places K)} (inc : U ⊆ T) {n : ℕ} (hn : 2≤n)
    {xs : Fin n → globalChars p K B} (ok : stagesWork B U xs) : stagesWork B T xs := by
  obtain ⟨h,works⟩ := ok
  let i : (U : Set (Places K)) ⊆ (↑T : Set (Places K)) := fun _ t => inc t
  refine ⟨h.trans i,fun d => ?_⟩
  simp only [tower17 h i]
  exact pullZero17 hn (fun j => pullChar (transition K h) (xs j)) (transition K i) (works d)

def fixedBound (p : ℕ) [Fact p.Prime] (B : Finset (Places K)) (S : Set (Places K)) :=
    ∀ a : globalChars p K B, ∃ U : Finset (Places K), B ⊆ U ∧ (U : Set _) ⊆ S ∧
      (U \ B).card ≤ 3*dimChars p K B ∧
      ∀ n (hn : 3≤n) (xs : Fin n → globalChars p K B), xs ⟨0,by omega⟩=a → stagesWork B U xs

def lineBound (p d : ℕ) := 3*d*((p^d - 1)/(p-1))

theorem boundZero (p : ℕ) : lineBound p 0 = 0 := by simp [lineBound]

def boundedCommon (p : ℕ) [Fact p.Prime] (B : Finset (Places K)) (S : Set (Places K)) :=
  ∃ T : Finset (Places K), B ⊆ T ∧ (T : Set _) ⊆ S ∧ (T \ B).card ≤ lineBound p (dimChars p K B) ∧
    ∀ n, 3≤n → ∀ xs : Fin n → globalChars p K B, stagesWork B T xs

theorem lineCount (B : Finset (Places K)) [Finite (globalChars p K B)] :
    Nat.card (Projectivization (ZMod p) (globalChars p K B)) =
      (p^(dimChars p K B)-1)/(p-1) := by
  letI : FiniteDimensional (ZMod p) (globalChars p K B) := Module.Finite.of_finite
  rw [Projectivization.card'',Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_eq_fintype_card,ZMod.card]
  <;> rfl

theorem projectiveCommon [Finite (globalChars p K B)] {S : Set (Places K)} (base : (B : Set _) ⊆ S)
    (fixed : fixedBound p B S) : boundedCommon p B S := by
  classical
  let I := Projectivization (ZMod p) (globalChars p K B)
  letI : Fintype I := Fintype.ofFinite _
  choose U hB hS size work using fixed
  let Y (i : I) := U i.rep \ B
  let X := Finset.univ.biUnion Y
  have subset (i : I) : U i.rep ⊆ B ∪ X := by
    intro v hv
    by_cases q : v ∈ B
    · exact Finset.mem_union_left _ q
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,q⟩⟩)
  refine ⟨B ∪ X,Finset.subset_union_left,?_,?_,?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hb|hx
    · exact base hb
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact hS i.rep (Finset.mem_sdiff.mp hi).1
  · calc
      _ ≤ X.card := Finset.card_le_card (by
        intro v hv
        obtain ⟨z,t⟩ := Finset.mem_sdiff.mp hv
        exact (Finset.mem_union.mp z).resolve_left t)
      _ ≤ ∑ i : I, (Y i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : I, 3 * dimChars p K B := Finset.sum_le_sum (fun i _ => size i.rep)
      _ = lineBound p (dimChars p K B) := by
        rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
          mul_comm,show Nat.card I = _ from lineCount (p:=p) B]
        rfl
  · intro n hn xs
    let j : Fin n := ⟨0,by omega⟩
    by_cases hz : xs j = 0
    · exact extendStages Finset.subset_union_left (by omega) (zeroStage hn xs hz)
    let i : I := Projectivization.mk (ZMod p) (xs j) hz
    obtain ⟨r,hr⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod p) (xs j) hz
    have rn := r.ne_zero
    apply extendStages (subset i) (by omega)
    apply scaleStages (r : ZMod p) rn xs
    exact work i.rep n hn _ (by change scaleChars (r : ZMod p) xs j = i.rep; unfold scaleChars; rw [if_pos (show j.val=0 from rfl)]; exact hr)

end
end PhaseSixteen
#check @PhaseSixteen.tower17
#print axioms PhaseSixteen.tower17
#check @PhaseSixteen.pullZero17
#print axioms PhaseSixteen.pullZero17
#check @PhaseSixteen.extendStages
#print axioms PhaseSixteen.extendStages
#check @PhaseSixteen.fixedBound
#print axioms PhaseSixteen.fixedBound
#check @PhaseSixteen.lineBound
#print axioms PhaseSixteen.lineBound
#check @PhaseSixteen.boundZero
#print axioms PhaseSixteen.boundZero
#check @PhaseSixteen.boundedCommon
#print axioms PhaseSixteen.boundedCommon
#check @PhaseSixteen.lineCount
#print axioms PhaseSixteen.lineCount
#check @PhaseSixteen.projectiveCommon
#print axioms PhaseSixteen.projectiveCommon
