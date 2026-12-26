import Density17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.Global TauCeti.ContCohomology MasseyResearch NumberField PhaseFourteen PhaseSixteen IsDedekindDomain Filter
open scoped Topology
open TauCeti TauCeti.RestrictedRamification Set
namespace MasseyResearch
noncomputable section
variable {K : Type} [Field K] [NumberField K]
abbrev primeNorm (v : Places K) : ℕ := v.asIdeal.absNorm
theorem sparsePrimeSelection {I : Type} [Countable I] [Nonempty I]
    (P : I → Set (Places K)) (hP : ∀ i,(P i).Infinite) :
    ∃ w : ℕ → Places K, StrictMono (primeNorm ∘ w) ∧
      (∀ n, 2^(n+1)<primeNorm (w n)) ∧ ∀ i,(Set.range w ∩ P i).Infinite := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  have fresh (n b : ℕ) : ∃ v ∈ P (f (Nat.unpair n).1),b < primeNorm v := by
    have fin : {v : Places K | primeNorm v ≤ b}.Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le b
    obtain ⟨v,hv,hb⟩ := (hP (f (Nat.unpair n).1)).exists_notMem_finset fin.toFinset
    exact ⟨v,hv,lt_of_not_ge (fun h => hb (fin.mem_toFinset.mpr h))⟩
  choose pick mem large using fresh
  let w : ℕ → Places K := Nat.rec (pick 0 2) (fun n v => pick (n+1) (max (2^(n+2)) (primeNorm v)))
  have step (n : ℕ) : w (n+1)=pick (n+1) (max (2^(n+2)) (primeNorm (w n))) := rfl
  have mono : StrictMono (primeNorm ∘ w) := strictMono_nat_of_lt_succ (fun n => by
    change primeNorm (w n)<primeNorm (w (n+1));rw [step];exact lt_of_le_of_lt (le_max_right ..) (large ..))
  have hit (n : ℕ) : w n∈P (f (Nat.unpair n).1) := by
    cases n with
    | zero => exact mem 0 2
    | succ n => rw [step];apply mem
  refine ⟨w,mono,?_,?_⟩
  · intro n;cases n with
    | zero => exact large 0 2
    | succ n => rw [step];exact lt_of_le_of_lt (le_max_left ..) (large ..)
  · intro i;obtain ⟨j,rfl⟩ := hf i
    apply Set.infinite_of_injective_forall_mem (f:=fun k : ℕ => w (Nat.pair j k))
    · intro x y eq
      have h := mono.injective (congrArg primeNorm eq)
      simpa using congrArg (fun u => (Nat.unpair u).2) h
    · intro k;exact ⟨⟨_,rfl⟩,by simpa using hit (Nat.pair j k)⟩
theorem sparseDirichletBound (w : ℕ → Places K) (growth : ∀ n,2^(n+1)<primeNorm (w n))
    {s : ℝ} (hs : 1<s) :
    Summable (fun n => (primeNorm (w n) : ℝ)^(-s)) ∧
    (∑' n,(primeNorm (w n) : ℝ)^(-s)) ≤ 1 := by
  have bound (n : ℕ) : (primeNorm (w n) : ℝ)^(-s) ≤ (1/2:ℝ)^n*(1/2) := by
    have lb : (2:ℝ)^(n+1) ≤ (primeNorm (w n):ℝ) := by exact_mod_cast (growth n).le
    have one : (1:ℝ) ≤ (primeNorm (w n):ℝ) := le_trans (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^(n+1)) lb
    calc
      _ ≤ (primeNorm (w n):ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le one (by linarith)
      _ = (primeNorm (w n):ℝ)⁻¹ := by rw [Real.rpow_neg (by positivity),Real.rpow_one]
      _ ≤ ((2:ℝ)^(n+1))⁻¹ := inv_anti₀ (by positivity) lb
      _ = _ := by rw [← inv_pow,pow_succ];norm_num
  have geo := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_right (1/2)
  have sum := geo.summable.of_nonneg_of_le (fun n => by positivity) bound
  exact ⟨sum,(sum.tsum_le_tsum bound geo.summable).trans (by rw [geo.tsum_eq];norm_num)⟩
end
end MasseyResearch

namespace PhaseSeventeen
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
theorem allFiniteChars (B : Finset (Places K)) : Finite (globalChars p K B) := by
  classical
  obtain ⟨F,⟨e⟩⟩ := historicalCopy K
  let Y := B.map (changePlaces e).toEmbedding
  have xy (v) : changePlaces e v ∈ (↑Y : Set _) ↔ v ∈ (↑B : Set _) := forwardMem e B v
  haveI := finiteGlobalCharacters F p Y
  let u := changeChars (p:=p) (across e xy)
  exact Finite.of_injective u u.injective

theorem sparseDensityZero (w : ℕ → Places K) (inj : Function.Injective w)
    (growth : ∀ n,2^(n+1)<primeNorm (w n)) (T : Finset (Places K)) :
    (Set.range w ∪ (T : Set (Places K))).HasDirichletDensity 0 := by
  apply (hasDirichletDensity_iff_of_subset_of_isBoundedUnder Set.subset_union_left
    (isBoundedUnder_primeIdealZetaSum_of_finite (T.finite_toSet.subset (fun v h => h.1.resolve_left h.2))) _).mp
  apply hasDirichletDensity_zero_of_isBoundedUnder
  apply isBoundedUnder_of_eventually_le (a := 1)
  apply eventually_nhdsWithin_of_forall
  intro s hs
  rw [Set.primeIdealZetaSum_def,← (Equiv.ofInjective w inj).tsum_eq]
  exact (sparseDirichletBound w growth hs).2

theorem sparseRank (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (T : Finset (Places K)) :
    ∃ S : Set (Places K), (T:Set _) ⊆ S ∧ S.HasDirichletDensity 0 ∧ rankTwoConditions (p:=p) τ S := by
  classical
  letI (B : Finset (Places K)) : Finite (globalChars p K B) := allFiniteChars B
  letI : Countable (Places K) := by
    have fin (n : ℕ) : {v : Places K | primeNorm v ≤ n}.Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n
    exact Set.countable_univ_iff.mp ((Set.countable_iUnion (fun n => (fin n).countable)).mono
      (fun v _ => Set.mem_iUnion.mpr ⟨primeNorm v,le_refl (primeNorm v)⟩))
  let I := Σ B : Finset (Places K), Σ a : globalChars p K B, Σ b : globalChars p K B,
    ↥(Set.range (fun g : GalS K B => (a.val g,b.val g)))
  letI : Nonempty I := ⟨⟨∅,0,0,⟨_,1,rfl⟩⟩⟩
  let P : I → Set (Places K) := fun ⟨B,a,b,t⟩ =>
    {v | v∉B ∧ frobeniusValue τ B v a=t.val.1 ∧ frobeniusValue τ B v b=t.val.2}
  have inf (i) : (P i).Infinite := by
    rcases i with ⟨B,a,b,⟨_,g,rfl⟩⟩
    exact simultaneousFrob τ B a b g
  obtain ⟨w,m,g,h⟩ := sparsePrimeSelection P inf
  have inj : Function.Injective w := fun _ _ e => m.injective (congrArg primeNorm e)
  refine ⟨Set.range w ∪ T,Set.subset_union_right,sparseDensityZero w inj g T,?_⟩
  intro B _ _
  constructor
  · intro a b ha hb
    obtain ⟨x,xa,xb⟩ := twoNonzero a b ha hb
    apply (h ⟨B,a,b,⟨_,x,rfl⟩⟩).mono
    rintro v ⟨vw,hv,h1,h2⟩
    exact ⟨Or.inl vw,hv,h1.symm ▸ xa,h2.symm ▸ xb⟩
  · intro a b ha hb
    obtain ⟨x,xa,xb⟩ := kernelWitness a b ha hb
    apply (h ⟨B,a,b,⟨_,x,rfl⟩⟩).mono
    rintro v ⟨vw,hv,h1,h2⟩
    exact ⟨Or.inl vw,hv,h1.trans xa,h2.symm ▸ xb⟩

theorem sparseVanishing [DecidableEq (Places K)] (par : Odd p ∨ IsTotallyComplex K)
    (roots : hasRoots K p) (T : Finset (Places K)) :
    ∃ S : Set (Places K), (T:Set _) ⊆ S ∧ ↑(primesOverP K p) ⊆ S ∧ S.HasDirichletDensity 0 ∧
      ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  obtain ⟨S,h,d,r⟩ := sparseRank (p:=p) (fun v => choices K (.inl v)) (T ∪ primesOverP K p)
  have above : (primesOverP K p:Set _)⊆S := fun _ hv => h (Finset.mem_union_right _ hv)
  exact ⟨S,fun _ hv => h (Finset.mem_union_left _ hv),above,d,theorem14 par roots _ S above r⟩
end PhaseSeventeen
#check @MasseyResearch.sparsePrimeSelection
#print axioms MasseyResearch.sparsePrimeSelection
#check @MasseyResearch.sparseDirichletBound
#print axioms MasseyResearch.sparseDirichletBound
#check @PhaseSeventeen.allFiniteChars
#print axioms PhaseSeventeen.allFiniteChars
#check @PhaseSeventeen.sparseDensityZero
#print axioms PhaseSeventeen.sparseDensityZero
#check @PhaseSeventeen.sparseRank
#print axioms PhaseSeventeen.sparseRank
#check @PhaseSeventeen.sparseVanishing
#print axioms PhaseSeventeen.sparseVanishing
