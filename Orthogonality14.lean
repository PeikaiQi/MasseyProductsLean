import Selected14
open TauCeti MasseyResearch NumberField IsDedekindDomain GroundTheory.Global PhaseThirteen
namespace PhaseFourteen
noncomputable section
set_option maxHeartbeats 2250000
set_option diagnostics true
set_option diagnostics.threshold 8000
set_option synthInstance.maxHeartbeats 160000
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [DecidableEq (Places K)]
  (e : placeEmbeddings K) (B A : Finset (Places K))
  (dis : Disjoint B A) (parity : Odd p ∨ IsTotallyComplex K)

include parity in
theorem zeroAtInfinity (w : InfinitePlace K)
    (x : scalarChars p (AbsoluteGaloisGroup w.Completion)) : x = 0 := by
  rcases parity with odd|tot
  · rcases w.isReal_or_isComplex with h|h
    · exact oddRealCharacters w h (fun hp => by rw [hp] at odd;exact (by decide : ¬Odd 2) odd) x
    · exact complexCharacters w h x
  · exact complexCharacters w (tot.isComplex w) x

def infinitePair (par : Odd p ∨ IsTotallyComplex K) (w : InfinitePlace K) :
    scalarChars p (AbsoluteGaloisGroup w.Completion) ≃ₗ[ZMod p]
      Module.Dual (ZMod p) (scalarChars p (AbsoluteGaloisGroup w.Completion)) := by
  letI : Subsingleton (scalarChars p (AbsoluteGaloisGroup w.Completion)) :=
    ⟨fun x y => (zeroAtInfinity par w x).trans (zeroAtInfinity par w y).symm⟩
  exact LinearEquiv.ofSubsingleton _ _

abbrev pairing (F : Type) [Field F] :=
  scalarChars p (AbsoluteGaloisGroup F) ≃ₗ[ZMod p]
    Module.Dual (ZMod p) (scalarChars p (AbsoluteGaloisGroup F))

def familySum {F : Type} [Field F] [NumberField F] (D : Finset (Places F))
    (T : (X : Type) → [Field X] → Type)
    (a : ∀ v : ↥D, T (v.val.adicCompletion F))
    (b : ∀ w : InfinitePlace F, T w.Completion) :
    ∀ k : oldPlaceIndex D, T (placeField F (actualPlace k))
  | .inl v => a v
  | .inr w => b w

def oldPair {F : Type} [Field F] [NumberField F] (D : Finset (Places F))
    (a : ∀ v : ↥D, pairing (p:=p) (v.val.adicCompletion F))
    (b : ∀ w : InfinitePlace F, pairing (p:=p) w.Completion) :
    ∀ k : oldPlaceIndex D, pairing (p:=p) (placeField F (actualPlace k)) :=
  familySum D (pairing (p:=p)) a b

abbrev fibre (F : Type) [Field F] := ↥(scalarChars p (AbsoluteGaloisGroup F))
def readOld (v : ↥B) (b : ∀ k : oldPlaceIndex B, oldLocalChars (p:=p) B k) :
    newLocalChars (p:=p) v.val :=
  (show fibre (p:=p) (placeField K (actualPlace (B:=B) (.inl v))) from b (.inl v))

theorem oldProp (P : (F : Type) → [Field F] → Prop) (w : InfinitePlace K)
    (a : P w.Completion) : P (placeField K (actualPlace (B:=B) (.inr w))) := a

include parity in
theorem zeroOld (w : InfinitePlace K) :
    ∀ x : oldLocalChars (p:=p) B (.inr w), x = 0 :=
  oldProp B (fun F _ => ∀ x : scalarChars p (AbsoluteGaloisGroup F), x = 0) w
    (zeroAtInfinity parity w)

include dis parity in
theorem splitCharacters (ar :
    ∃ P : (v : ↥(B ∪ A : Finset _)) → newLocalChars (p:=p) v.val ≃ₗ[ZMod p] Module.Dual (ZMod p) (newLocalChars (p:=p) v.val),
      ∀ x : ∀ v : ↥(B ∪ A : Finset _), newLocalChars (p:=p) v.val,
        (∀ y : globalChars p K (↑(B ∪ A : Finset _)), ∑ v, P v (x v)
          (charLoc (fun q => e (.inl q)) (↑(B ∪ A : Finset _)) v.val y) = 0) →
          ∃ z : globalChars p K (↑(B ∪ A : Finset _)), ∀ v : ↥(B ∪ A : Finset _),
            charLoc (fun q => e (.inl q)) (↑(B ∪ A : Finset _)) v.val z = x v) : finiteOrthogonality (p:=p) e B A := by
  classical
  let W := B ∪ A
  let i : ↥B → ↥W := fun v => ⟨v.val,Finset.mem_union_left _ v.property⟩
  let j : ↥A → ↥W := fun v => ⟨v.val,Finset.mem_union_right _ v.property⟩
  obtain ⟨T, lifts⟩ := ar
  let P := oldPair (p:=p) B (fun v => T (i v)) (infinitePair parity)
  refine ⟨P,fun v => T (j v),?_⟩
  intro b c ann
  let x (v : ↥W) : newLocalChars (p:=p) v.val :=
    if hv : v.val ∈ B then readOld B ⟨v.val,hv⟩ b
    else c ⟨v.val,(Finset.mem_union.mp v.property).resolve_left hv⟩
  have xi (v : ↥B) : x (i v) = readOld B v b := by dsimp only [x,i]; rw [dif_pos v.property]
  have xj (v : ↥A) : x (j v) = c v :=
    by dsimp only [x,j]; rw [dif_neg (fun hv => Finset.disjoint_left.mp dis hv v.property)]
  obtain ⟨z,hz⟩ := lifts x (fun y => by
    let f := fun v : ↥W => T v (x v) (charLoc (fun q => e (.inl q)) (↑W) v.val y)
    have hs := sumPlaces (p:=p) B A dis f (fun _ => 0)
    rw [Finset.sum_const_zero,add_zero] at hs
    refine hs.symm.trans (Eq.trans ?_ (ann y))
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro k _
      cases k with
      | inl v =>
        dsimp only [Sum.elim_inl]
        refine Eq.trans (congrArg (fun u => T (i v) u
          (charLoc (fun q => e (.inl q)) (↑W) v.val y)) (xi v)) ?_
        rfl
      | inr w =>
        dsimp only [Sum.elim_inr]
        symm
        exact (show P (.inr w) (b (.inr w)) (oldRestriction e B A y (.inr w)) = 0 from by
          have eq : b (.inr w) = 0 := zeroOld B parity w _
          rw [eq,map_zero]
          rfl)
    · apply Finset.sum_congr rfl
      intro v _
      exact congrArg (fun u => T (j v) u
        (charLoc (fun q => e (.inl q)) (↑W) v.val y)) (xj v))
  refine ⟨z,?_,fun v => (hz (j v)).trans (xj v)⟩
  funext k
  cases k with
  | inl v =>
    have ht := (hz (i v)).trans (xi v)
    exact ht
  | inr w => exact (zeroOld B parity w _).trans (zeroOld B parity w _).symm
end
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : FiniteSubfield} [DecidableEq (Places K.1)]
  (e : placeEmbeddings K.1) (B A : Finset (Places K.1))
  (dis : Disjoint B A) (parity : Odd p ∨ IsTotallyComplex K.1)

include dis parity in
theorem finiteOrthogonalityAt (h : hasRoots K.1 p)
    (cover : ∀ v : Places K.1, (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ B) :
    finiteOrthogonality (p:=p) e B A := by
  exact splitCharacters e B A dis parity
    (selectedCharacters e (B ∪ A) (fun v hv => Finset.mem_union_left _ (cover v hv)) parity h)
end
end PhaseFourteen
#check @PhaseFourteen.zeroAtInfinity
#print axioms PhaseFourteen.zeroAtInfinity
#check @PhaseFourteen.infinitePair
#print axioms PhaseFourteen.infinitePair
#check @PhaseFourteen.finiteOrthogonalityAt
#print axioms PhaseFourteen.finiteOrthogonalityAt
#check @PhaseFourteen.pairing
#print axioms PhaseFourteen.pairing
#check @PhaseFourteen.oldPair
#print axioms PhaseFourteen.oldPair
#check @PhaseFourteen.familySum
#print axioms PhaseFourteen.familySum
#check @PhaseFourteen.splitCharacters
#print axioms PhaseFourteen.splitCharacters
#check @PhaseFourteen.fibre
#print axioms PhaseFourteen.fibre
#check @PhaseFourteen.readOld
#print axioms PhaseFourteen.readOld
#check @PhaseFourteen.oldProp
#print axioms PhaseFourteen.oldProp
#check @PhaseFourteen.zeroOld
#print axioms PhaseFourteen.zeroOld
