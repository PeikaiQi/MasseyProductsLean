import Chars18
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : FiniteSubfield} (e : placeEmbeddings K.1) (V : Finset (Places K.1))
local notation "Ω" => AlgebraicClosure ℚ
local notation "C" => IsAlgClosure.equiv K.1 (SeparableClosure K.1) Ω
local notation "gc" => autChange (stageIso (↑V : Set (Places K.1)) C)
local notation "ψ" => gsRealFamily (K:=K) (↑V) (realChoice (K:=K) e)
local notation "G" => galUnramifiedOutside K.1 Ω (↑V)

def atArch {F : Type} [Field F] [NumberField F] (t : placeEmbeddings F) (B : Finset (Places F)) (v : RealIndex F) :
    AbsoluteGaloisGroup v.val.Completion →ₜ* GalS F B :=
  realLoc t B v

theorem realCharSquare (v : RealIndex K.1) (x : scalarChars p G) :
    pullChar ((ψ) v) x = changeChars (archIso (K:=K) v)
      (pullChar (atArch e V v) (pullChar (asMap (gc)) x)) :=
  by
    apply Subtype.ext
    funext σ
    apply congrArg x.val
    have eq := archBack (K:=K) e V v σ
    have z := (congrArg (gc) eq.symm).trans ((gc).apply_symm_apply _)
    exact z.symm

abbrev archChars {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (v : InfinitePlace F) :=
  ↥(scalarChars p (AbsoluteGaloisGroup v.Completion))

theorem selectedBoth (cover : ∀ v : Places K.1, (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ V)
    (even : Even p) (h : hasRoots K.1 p) :
    ∃ (P : (v : ↥V) → pairing (p:=p) (v.val.adicCompletion K.1))
      (Q : (v : RealIndex K.1) → pairing (p:=p) v.val.Completion),
      ∀ (x : ∀ v : ↥V, newLocalChars (p:=p) v.val) (w : ∀ v : RealIndex K.1, archChars p v.val),
        (∀ y : globalChars p K.1 (↑V), (∑ v, P v (x v)
          (charLoc (fun q => e (.inl q)) (↑V) v.val y)) + (∑ v, Q v (w v) (pullChar (atArch e V v) y)) = 0) →
          ∃ z : globalChars p K.1 (↑V), (∀ v : ↥V,
            charLoc (fun q => e (.inl q)) (↑V) v.val z = x v) ∧ (∀ v, pullChar (atArch e V v) z = w v) := by
  let a (v : ↥V) := changeChars (p:=p) (localIso (K:=K) V v)
  let b (v : RealIndex K.1) := changeChars (p:=p) (archIso (K:=K) v)
  have hyp := bothCharacters (K:=K) (p:=p) (↑V) (fun v => finiteChoice (K:=K) e v.val) cover (realChoice (K:=K) e) even h
  let P := hyp.choose
  let Q := hyp.choose_spec.choose
  have ar := hyp.choose_spec.choose_spec
  refine ⟨fun v => ((a v).trans (P v)).trans (a v).dualMap,fun v => ((b v).trans (Q v)).trans (b v).dualMap,?_⟩
  intro x w ann
  have lift := ar (fun v => a v (x v)) (fun v => b v (w v)) (fun y => by
    refine Eq.trans ?_ (ann (pullChar (asMap (gc)) y))
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro v _
      exact congrArg (P v (a v (x v))) (charSquare e V v y)
    · apply Finset.sum_congr rfl
      intro v _
      exact congrArg (Q v (b v (w v))) (realCharSquare e V v y))
  let z := lift.choose
  have hz := lift.choose_spec.1
  have hw := lift.choose_spec.2
  exact ⟨pullChar (asMap (gc)) z,fun v =>
    (a v).injective ((charSquare e V v z).symm.trans (hz v)),fun v =>
    (b v).injective ((realCharSquare e V v z).symm.trans (hw v))⟩
end
end PhaseEighteen
#check @PhaseEighteen.realCharSquare
#print axioms PhaseEighteen.realCharSquare
#check @PhaseEighteen.selectedBoth
#print axioms PhaseEighteen.selectedBoth
