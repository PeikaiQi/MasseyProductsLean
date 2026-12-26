import Transport17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.Global TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch NumberField PhaseFourteen PhaseSixteen IsDedekindDomain
namespace PhaseSeventeen
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem historicalCopy (K : Type) [Field K] [NumberField K] :
    ∃ F : FiniteSubfield, Nonempty (K ≃+* F.1) := by
  let j : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  exact ⟨⟨j.fieldRange,j.equivFieldRange.toLinearEquiv.finiteDimensional⟩,⟨j.equivFieldRange.toRingEquiv⟩⟩

def choices (K : Type) [Field K] [NumberField K] : placeEmbeddings K := fun _ => IsSepClosed.lift

theorem sameCard {L : Type} [Field L] [NumberField L] (e : K ≃+* L)
    [DecidableEq (Places K)] [DecidableEq (Places L)] (X : Finset (Places K)) (V : Finset (Places L)) :
    (backSet e V \ X).card = (V \ X.map (changePlaces e).toEmbedding).card := by
  rw [← Finset.card_map (changePlaces e).toEmbedding]
  congr 1
  ext w
  obtain ⟨v,rfl⟩ := (changePlaces e).surjective w
  rw [forwardMem,Finset.mem_sdiff,Finset.mem_sdiff,forwardMem,backMem]

variable [DecidableEq (Places K)]
theorem ordinaryBounds (par : Odd p ∨ IsTotallyComplex K) (roots : hasRoots K p)
    (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (Places K)) (rank : rankTwoConditions (p:=p) τ S)
    (X : Finset (Places K)) (above : primesOverP K p ⊆ X) (base : ↑X ⊆ S) :
    fixedBound p X S ∧ boundedCommon p X S := by
  classical
  obtain ⟨F,⟨e⟩⟩ := historicalCopy K
  let σ := choices F.1
  let Y := X.map (changePlaces e).toEmbedding
  let T := (changePlaces e) '' S
  have xy (v) : changePlaces e v ∈ (↑Y : Set _) ↔ v ∈ (↑X : Set _) := forwardMem e X v
  have st (v) : changePlaces e v ∈ T ↔ v ∈ S := (changePlaces e).injective.mem_set_image
  have above' : primesOverP F.1 p ⊆ Y := by
    intro w hw
    obtain ⟨v,rfl⟩ := (changePlaces e).surjective w
    exact (xy v).mpr (above ((mem_primesOverP K p v).mpr ((coverChange e v p).mp ((mem_primesOverP F.1 p _).mp hw))))
  have sub : (↑Y : Set _) ⊆ T := by
    intro w hw
    obtain ⟨v,rfl⟩ := (changePlaces e).surjective w
    exact (st v).mpr (base ((xy v).mp hw))
  have rt : hasRoots F.1 p := by
    obtain ⟨z,hz⟩ := roots
    exact ⟨e z,hz.map_of_injective e.injective⟩
  have par' : Odd p ∨ IsTotallyComplex F.1 := by
    rcases par with h|h
    · exact Or.inl h
    letI := e.toRingHom.toAlgebra
    exact Or.inr (isTotallyComplex_of_algebra (F:=K) F.1)
  have rank' := transferRank e st τ (fun v => σ (.inl v)) rank
  obtain ⟨fixed,common⟩ := remark95 σ par' T rt rank' Y above' sub
  let u := changeChars (p:=p) (across e xy)
  have dim : dimChars p K X = dimChars p F.1 Y := u.finrank_eq
  have down (V : Finset (Places F.1)) (i : Y ⊆ V) (j : ↑V ⊆ T) :
      X ⊆ backSet e V ∧ (↑(backSet e V) : Set _) ⊆ S :=
    ⟨fun v hv => (backMem e V v).mp (i ((xy v).mpr hv)),
     fun v hv => (st v).mp (j ((backMem e V v).mpr hv))⟩
  constructor
  · intro a
    obtain ⟨V,i,j,bnd,ok⟩ := fixed (u a)
    refine ⟨backSet e V,(down V i j).1,(down V i j).2,?_,?_⟩
    · rw [sameCard,dim];exact bnd
    intro n hn xs h
    exact stageTransport e xy hn xs (ok n hn _ (congrArg u h))
  · obtain ⟨V,i,j,bnd,ok⟩ := common
    refine ⟨backSet e V,(down V i j).1,(down V i j).2,?_,fun n hn xs => stageTransport e xy hn xs (ok n hn _)⟩
    rw [sameCard,dim];exact bnd

theorem theorem94 (par : Odd p ∨ IsTotallyComplex K)
    (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (Places K)) : quantitativeStatement (p:=p) τ S := by
  intro roots _ rank X above base
  obtain ⟨fixed,T,bt,ts,_,ok⟩ := ordinaryBounds par roots τ S rank X above base
  choose U hu using fixed
  exact ⟨U,hu,T,bt,ts,ok⟩

theorem ordinaryA (par : Odd p ∨ IsTotallyComplex K) (roots : hasRoots K p)
    (B : Finset (Places K)) (above : primesOverP K p ⊆ B) :
    uniformConclusion (p:=p) B Set.univ ∧ boundedCommon p B Set.univ :=
  ⟨theorem94 par (fun v => choices K (.inl v)) Set.univ roots (Set.subset_univ _) (fullDetection (choices K)) B above (Set.subset_univ _),
    (ordinaryBounds par roots (fun v => choices K (.inl v)) Set.univ (fullDetection (choices K)) B above (Set.subset_univ _)).2⟩

theorem theorem14 (par : Odd p ∨ IsTotallyComplex K) (roots : hasRoots K p)
    (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (Places K)) (base : ↑(primesOverP K p) ⊆ S)
    (rank : rankTwoConditions (p:=p) τ S) :
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  classical
  exact partTwoFromQuantitative τ (theorem94 par τ S) roots base rank
theorem absoluteWithRoots (par : Odd p ∨ IsTotallyComplex K) (roots : hasRoots K p) :
    ∀ n, 3≤n → ∀ χ : Fin n → AbsoluteGaloisGroup K → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  intro n hn χ defn
  haveI : NeZero n := ⟨by omega⟩
  let q := restrictionS K (SeparableClosure K) Set.univ
  have sub : q.ker ≤ ⊥ := absoluteDescent Set.univ ⊥
    (show IsClosed ({1} : Set (AbsoluteGaloisGroup K)) from isClosed_singleton)
    (fun v hv => False.elim (hv trivial))
  have inj : Function.Injective q := by
    intro a b he
    apply inv_mul_eq_one.mp
    apply (show a⁻¹*b ∈ q.ker → a⁻¹*b=1 from fun h => sub h)
    change q (a⁻¹*b)=1
    rw [map_mul,map_inv,he,inv_mul_cancel]
  obtain ⟨x,dx,back⟩ := descendSystemAlong q (restrictionQuotient K Set.univ) hn defn.some
    (fun a b h => by rw [inj h])
  let xs (i : Fin n) : globalChars p K Set.univ := ⟨x i,dx.some.continuous_adjacent i,dx.some.adjacent_mul (by omega) i⟩
  have ok := theorem14 par roots (fun v => choices K (.inl v)) Set.univ (Set.subset_univ _) (fullDetection (choices K)) n hn x dx
  rw [← show (fun i => x i ∘ q)=χ from funext back]
  exact pullZero17 (by omega) xs q ok

end
end PhaseSeventeen
#check @PhaseSeventeen.historicalCopy
#print axioms PhaseSeventeen.historicalCopy
#check @PhaseSeventeen.sameCard
#print axioms PhaseSeventeen.sameCard
#check @PhaseSeventeen.ordinaryBounds
#print axioms PhaseSeventeen.ordinaryBounds
#check @PhaseSeventeen.theorem94
#print axioms PhaseSeventeen.theorem94
#check @PhaseSeventeen.ordinaryA
#print axioms PhaseSeventeen.ordinaryA
#check @PhaseSeventeen.theorem14
#print axioms PhaseSeventeen.theorem14
#check @PhaseSeventeen.absoluteWithRoots
#print axioms PhaseSeventeen.absoluteWithRoots
