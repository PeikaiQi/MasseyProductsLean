import Stages18
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
open TauCeti.RestrictedRamification PhaseSixteen PhaseSeventeen
section
open MasseyResearch GroundTheory.Global NumberField
attribute [local instance] PhaseSixteen.scalarAct PhaseSixteen.scalarCont
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)]
    (e : placeEmbeddings K.1) (h : hasRoots K.1 p)
    (V : Finset (Places K.1)) (above : primesOverP K.1 p ⊆ V)
    {n : ℕ} (hn : 3≤n) {χ : Fin n → GalS K.1 V → ZMod p} (D : DefiningSystem (GalS K.1 V) (ZMod p) n χ)
include h above in
theorem preparedAt [NeZero n] (onto : Function.Surjective (pushShaOne (selectedLoc e (↑V)) (projectedDual (ZMod p) (sequenceZM D hn))))
    (t : scalarChars p (GalS K.1 V))
    (loc : ∀ j, localColumnEquation (sequenceZM D hn).inclDistribMulActionHom D hn (selectedLoc e (↑V)) j
       (pullChar (selectedLoc e (↑V) j) t)) :
    MasseyContainsZero χ := by
  have pair := ((PhaseEighteen.classicalAt e h).2.2 V above).2 n hn χ D
  exact adjustedAdmissibleColumn (fun _ _ => rfl) (sequenceZM D hn).inclDistribMulActionHom D hn
    (prefixCoordinate D hn) (selectedLoc e (↑V)) (prefixAxis D hn) (lastCoordZero D hn)
    (prefixActionCoordinates D hn) ∅ (fun x => x=t)
    (fun _ => ⟨t,rfl,fun j => False.elim j.property⟩)
    (fun _ hj => False.elim hj) (fun j _ x eq => eq ▸ loc j)
    (preparedSeparation e (↑V) D hn pair onto)
end
section

attribute [local instance] PhaseSixteen.scalarAct PhaseSixteen.scalarCont
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)]
theorem buildSelectedPreparation (e : placeEmbeddings K.1)
    (roots : hasRoots K.1 p) (B : Finset (Places K.1)) (above : primesOverP K.1 p ⊆ B)
    (S : Set (Places K.1)) (a : globalChars p K.1 B) (U : Finset (Places K.1))
    (h : (B : Set _) ⊆ (↑U : Set (Places K.1))) (selected :
      ∃ (A : Finset (Places K.1)) (q : Places K.1) (T : Finset (Places K.1)), U=insert q (B∪A)∪T ∧
        ↑A ⊆ {v | v∈S ∧ v∉B} ∧ q∈S ∧ q∉B∪A ∧ detectionKernel (charLoc (fun v => e (.inl v)) B) A=Submodule.span (ZMod p) {a} ∧
        charLoc (fun v => e (.inl v)) B q a≠0 ∧ ↑T ⊆ {v | v∈S ∧ v∉insert q (B∪A) ∧ charLoc (fun v => e (.inl v)) B v a≠0} ∧
        detectionKernel (charLoc (p:=p) (fun v => e (.inl v)) (insert q (B∪A) : Finset _)) T=⊥ )
    (n : ℕ) (hn : 3 ≤ n) (xs : Fin n → globalChars p K.1 B) (first : xs ⟨0,by omega⟩ = a) :
    stagesWork B U xs := by
  classical
  have dual := PhaseEighteen.classicalAt e roots
  refine ⟨h,fun defn => ?_⟩
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨A,q,T,rfl,inside,hq,fresh,detect,vis,visible,detT⟩ := selected
  let X := insert q (B∪A)
  let V := X∪T
  have bx : B⊆X := fun v hv => Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)
  have ax : A⊆X := fun v hv => Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)
  have xv : X⊆V := Finset.subset_union_left
  have subA : (↑A : Set (Places K.1)) ⊆ (↑V : Set (Places K.1)) := Finset.coe_subset.mpr (ax.trans xv)
  have qV : q∈V := xv (Finset.mem_insert_self _ _)
  let e0 := fun v : Places K.1 => e (.inl v)
  let ys (i : Fin n) := pullChar (transition K.1 h) (xs i)
  obtain ⟨D⟩ := defn
  let D0 := restrictSystem xs D (transition K.1 h)
  letI : Finite (ramifiedAndInfinite (K:=K.1) (↑V : Set (Places K.1))) := finiteSelectedPlaces V
  letI : Fintype (ramifiedAndInfinite (K:=K.1) (↑V : Set (Places K.1))) := Fintype.ofFinite _
  obtain ⟨P0,Pr⟩ := dual.2.2 V (above.trans (bx.trans xv))
  haveI : Finite (globalChars p K.1 V) := PhaseSixteen.finiteAt V (above.trans (bx.trans xv))
  have H0 := scalarDualHasse e (↑V) P0 (arithmeticScalarShaZero h e A subA q qV a detect vis
    (AddMonoidHom.id (ZMod p)) Function.injective_id (fun _ _ => rfl))
  have first' (g : GalS K.1 V) : (ys ⟨0,by omega⟩).val g=a.val (transition K.1 h g) :=
    congrArg (fun z : globalChars p K.1 B => z.val (transition K.1 h g)) first
  obtain ⟨E,_,_,onto⟩ := preparedPrefixByRank V h e hn A subA a detect first' H0 q qV vis D0 (initialPrefixInflates (transition K.1 h) hn xs D)
  have disj : Disjoint X T := Finset.disjoint_left.mpr (fun ⦃v⦄ hx ht => (visible ht).2.1 hx)
  have approx := approximationAtDetection e X T (dual.2.1 X T (above.trans bx) disj) detT
  have see (v) (ht : v∈T) : pullChar (restrictedLoc K.1 e (↑V) (.inl v)) (ys ⟨0,by omega⟩)≠0 := by
    have ne := (visible ht).2.2
    intro z;apply ne
    have at0 := (charLocInflate e0 h (xs ⟨0,by omega⟩) v).symm.trans z
    exact (congrArg (charLoc e0 (↑B) v) first).symm.trans at0
  obtain ⟨t,good⟩ := allPlaceCorrection e X T hn ys E dual.1 see approx
  exact PhaseEighteen.preparedAt e roots V (above.trans (bx.trans xv)) hn E onto t good
end
section

variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)]
    (e : placeEmbeddings K.1) (S : Set (Places K.1))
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
  exact ⟨U,inc,sub,bound,PhaseEighteen.buildSelectedPreparation e roots B above S a U inc sel⟩

theorem remark95 (roots : hasRoots K.1 p)
    (rank : rankTwoConditions (p:=p) (fun v => e (.inl v)) S)
    (B : Finset (Places K.1)) (above : primesOverP K.1 p ⊆ B) (base : ↑B ⊆ S) :
    fixedBound p B S ∧ boundedCommon p B S := by
  have h := PhaseEighteen.quantitativeAdmissible e S roots B above base (rank B above base).2
    (fun U inc u => (rank U (above.trans inc) u).1)
  haveI := finiteGlobalCharacters K p B
  exact ⟨h,projectiveCommon base h⟩

theorem manuscriptQuantitative : quantitativeStatement (p:=p) (fun v => e (.inl v)) S := by
  intro roots _ rank B above base
  obtain ⟨fixed,T,bt,ts,_,ok⟩ := PhaseEighteen.remark95 e S roots rank B above base
  choose U hu using fixed
  exact ⟨U,hu,T,bt,ts,ok⟩
end
end
end PhaseEighteen

#check @PhaseEighteen.preparedAt
#print axioms PhaseEighteen.preparedAt
#check @PhaseEighteen.buildSelectedPreparation
#print axioms PhaseEighteen.buildSelectedPreparation
#check @PhaseEighteen.quantitativeAdmissible
#print axioms PhaseEighteen.quantitativeAdmissible
#check @PhaseEighteen.remark95
#print axioms PhaseEighteen.remark95
#check @PhaseEighteen.manuscriptQuantitative
#print axioms PhaseEighteen.manuscriptQuantitative
