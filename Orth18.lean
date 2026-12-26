import Selected18
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [DecidableEq (Places K)]
  (e : placeEmbeddings K) (B A : Finset (Places K)) (dis : Disjoint B A)

def allPair (Q : (v : RealIndex K) → pairing (p:=p) v.val.Completion)
    (w : InfinitePlace K) : pairing (p:=p) w.Completion := by
  classical
  exact if h : w.IsReal then Q ⟨w,h⟩ else by
    letI : Subsingleton (scalarChars p (AbsoluteGaloisGroup w.Completion)) :=
      ⟨fun x y => (complexCharacters w (w.isReal_or_isComplex.resolve_left h) x).trans
        (complexCharacters w (w.isReal_or_isComplex.resolve_left h) y).symm⟩
    exact LinearEquiv.ofSubsingleton _ _

variable [Fintype (RealIndex K)]
theorem archSum (Q : (v : RealIndex K) → pairing (p:=p) v.val.Completion)
    (x y : ∀ w : InfinitePlace K, archChars p w) :
    (∑ v : RealIndex K,Q v (x v.val) (y v.val)) =
    ∑ w,allPair Q w (x w) (y w) := by
  classical
  let f (w : InfinitePlace K) := allPair Q w (x w) (y w)
  have h : (∑ v : RealIndex K, f v.val) = ∑ v, f v := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro w hw
      have nr : ¬ w.IsReal := fun hh => hw ⟨⟨w,hh⟩,rfl⟩
      have a := complexCharacters w (w.isReal_or_isComplex.resolve_left nr) (x w)
      unfold f
      rw [a,map_zero];rfl
    · intro; rfl
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro w _
  unfold f allPair
  rw [dif_pos w.property]

def readR (v : InfinitePlace K) :
    fibre (p:=p) (placeField K (actualPlace (B:=B) (.inr v))) ≃ fibre (p:=p) v.Completion :=
  Equiv.refl _

theorem readRest (v : RealIndex K) (z : globalChars p K (↑(B∪A : Finset _))) :
    readR (p:=p) B v.val (oldRestriction e B A z (.inr v.val)) = pullChar (atArch e (B∪A) v) z := by
  apply Subtype.ext
  funext σ
  apply congrArg z.val
  rfl

theorem oldEquality (z : globalChars p K (↑(B∪A : Finset _)))
    (b : ∀ k : oldPlaceIndex B,oldLocalChars (p:=p) B k)
    (hs : ∀ v : ↥B, charLoc (fun q => e (.inl q)) (↑(B∪A : Finset _)) v.val z = readOld B v b)
    (hr : ∀ v : RealIndex K, pullChar (atArch e (B∪A) v) z = readR (p:=p) B v.val (b (.inr v.val))) :
    oldRestriction e B A z = b := by
  funext k
  cases k with
  | inl v => exact hs v
  | inr v =>
    rcases v.isReal_or_isComplex with h|hc
    · exact (readR (p:=p) B v).injective ((readRest e B A ⟨v,h⟩ z).trans (hr ⟨v,h⟩))
    · have triv : ∀ x : oldLocalChars (p:=p) B (.inr v), x=0 :=
        oldProp B (fun F _ => ∀ x : scalarChars p (AbsoluteGaloisGroup F), x=0) v
          (complexCharacters v hc)
      exact (triv _).trans (triv _).symm

include dis in
theorem splitBoth (ar :
    ∃ (P : (v : ↥(B∪A : Finset _)) → pairing (p:=p) (v.val.adicCompletion K))
      (Q : (v : RealIndex K) → pairing (p:=p) v.val.Completion),
      ∀ (x : ∀ v : ↥(B∪A : Finset _), newLocalChars (p:=p) v.val) (w : ∀ v : RealIndex K, archChars p v.val),
        (∀ y : globalChars p K (↑(B∪A : Finset _)), (∑ v, P v (x v)
          (charLoc (fun q => e (.inl q)) (↑(B∪A : Finset _)) v.val y)) + (∑ v, Q v (w v) (pullChar (atArch e (B∪A) v) y)) = 0) →
          ∃ z : globalChars p K (↑(B∪A : Finset _)), (∀ v : ↥(B∪A : Finset _),
            charLoc (fun q => e (.inl q)) (↑(B∪A : Finset _)) v.val z = x v) ∧ (∀ v, pullChar (atArch e (B∪A) v) z = w v)) :
    finiteOrthogonality (p:=p) e B A := by
  classical
  let W := B ∪ A
  let i : ↥B → ↥W := fun v => ⟨v.val,Finset.mem_union_left _ v.property⟩
  let j : ↥A → ↥W := fun v => ⟨v.val,Finset.mem_union_right _ v.property⟩
  obtain ⟨T,Q,lifts⟩ := ar
  let P := oldPair (p:=p) B (fun v => T (i v)) (allPair Q)
  refine ⟨P,fun v => T (j v),?_⟩
  intro b c ann
  let x (v : ↥W) : newLocalChars (p:=p) v.val :=
    if hv : v.val ∈ B then readOld B ⟨v.val,hv⟩ b
    else c ⟨v.val,(Finset.mem_union.mp v.property).resolve_left hv⟩
  have xi (v : ↥B) : x (i v) = readOld B v b := by dsimp only [x,i]; rw [dif_pos v.property]
  have xj (v : ↥A) : x (j v) = c v :=
    by dsimp only [x,j]; rw [dif_neg (fun hv => Finset.disjoint_left.mp dis hv v.property)]

  let w (v : InfinitePlace K) : archChars p v := readR (p:=p) B v (b (.inr v))
  obtain ⟨z,hz,hw⟩ := lifts x (fun i => w i.val) (fun y => by
    let f := fun v : ↥W => T v (x v) (charLoc (fun q => e (.inl q)) (↑W) v.val y)
    let u (v : InfinitePlace K) : archChars p v := readR (p:=p) B v (oldRestriction e B A y (.inr v))
    have hs := sumPlaces (p:=p) B A dis f (fun i => allPair Q i (w i) (u i))
    refine Eq.trans ?_ ((congrArg (fun a => (∑ v,f v)+a) (archSum Q w u)).trans (hs.symm.trans (Eq.trans ?_ (ann y))))
    · apply congrArg (fun a => (∑ v,f v)+a)
      apply Finset.sum_congr rfl
      intro v _
      exact congrArg (Q v (w v.val)) (readRest e B A v y).symm
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro k _
      cases k with
      | inl v =>
        dsimp only [Sum.elim_inl]
        refine Eq.trans (congrArg (fun u => T (i v) u
          (charLoc (fun q => e (.inl q)) (↑W) v.val y)) (xi v)) ?_
        rfl

      | inr w => rfl
    · apply Finset.sum_congr rfl
      intro v _
      exact congrArg (fun u => T (j v) u
        (charLoc (fun q => e (.inl q)) (↑W) v.val y)) (xj v))
  refine ⟨z,?_,fun v => (hz (j v)).trans (xj v)⟩
  exact oldEquality e B A z b (fun v => (hz (i v)).trans (xi v)) hw
end
end PhaseEighteen
#check @PhaseEighteen.allPair
#print axioms PhaseEighteen.allPair
#check @PhaseEighteen.archSum
#print axioms PhaseEighteen.archSum
#check @PhaseEighteen.readR
#print axioms PhaseEighteen.readR
#check @PhaseEighteen.readRest
#print axioms PhaseEighteen.readRest
#check @PhaseEighteen.oldEquality
#print axioms PhaseEighteen.oldEquality
#check @PhaseEighteen.splitBoth
#print axioms PhaseEighteen.splitBoth
