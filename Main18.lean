import Prepare18
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
open TauCeti.RestrictedRamification PhaseSixteen PhaseSeventeen
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
variable [DecidableEq (Places K)]
theorem bounds (roots : hasRoots K p)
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
  have rank' := transferRank e st τ (fun v => σ (.inl v)) rank
  obtain ⟨fixed,common⟩ := PhaseEighteen.remark95 σ T rt rank' Y above' sub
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

theorem theorem94
    (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (Places K)) : quantitativeStatement (p:=p) τ S := by
  intro roots _ rank X above base
  obtain ⟨fixed,T,bt,ts,_,ok⟩ := bounds roots τ S rank X above base
  choose U hu using fixed
  exact ⟨U,hu,T,bt,ts,ok⟩

theorem theoremA (roots : hasRoots K p)
    (B : Finset (Places K)) (above : primesOverP K p ⊆ B) :
    uniformConclusion (p:=p) B Set.univ ∧ boundedCommon p B Set.univ :=
  ⟨PhaseEighteen.theorem94 (fun v => choices K (.inl v)) Set.univ roots (Set.subset_univ _) (fullDetection (choices K)) B above (Set.subset_univ _),
    (bounds roots (fun v => choices K (.inl v)) Set.univ (fullDetection (choices K)) B above (Set.subset_univ _)).2⟩

theorem theorem14 (roots : hasRoots K p)
    (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (Places K)) (base : ↑(primesOverP K p) ⊆ S)
    (rank : rankTwoConditions (p:=p) τ S) :
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  classical
  exact partTwoFromQuantitative τ (PhaseEighteen.theorem94 τ S) roots base rank
theorem absoluteWithRoots (roots : hasRoots K p) :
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
  have ok := PhaseEighteen.theorem14 roots (fun v => choices K (.inl v)) Set.univ (Set.subset_univ _) (fullDetection (choices K)) n hn x dx
  rw [← show (fun i => x i ∘ q)=χ from funext back]
  exact pullZero17 (by omega) xs q ok

end
end PhaseEighteen

#check @PhaseEighteen.bounds
#print axioms PhaseEighteen.bounds
#check @PhaseEighteen.theorem94
#print axioms PhaseEighteen.theorem94
#check @PhaseEighteen.theoremA
#print axioms PhaseEighteen.theoremA
#check @PhaseEighteen.theorem14
#print axioms PhaseEighteen.theorem14
#check @PhaseEighteen.absoluteWithRoots
#print axioms PhaseEighteen.absoluteWithRoots
