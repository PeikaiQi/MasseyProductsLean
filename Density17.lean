import Ordinary17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.LocalField GroundTheory.Global GroundTheory.Global.IdeleGroup TauCeti TauCeti.RestrictedRamification MasseyResearch NumberField Filter
open scoped Topology
open TauCeti.ContCohomology PhaseFourteen PhaseSixteen IsDedekindDomain
namespace PhaseSeventeen
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem addDensity {A B : Set (Places K)} {a b : ℝ} (dis : Disjoint A B)
    (ha : A.HasDirichletDensity a) (hb : B.HasDirichletDensity b) :
    (A ∪ B).HasDirichletDensity (a+b) := by
  unfold Set.HasDirichletDensity at *
  apply (ha.add hb).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Pi.add_apply,primeIdealZetaSum_union dis (show 1<s from hs),add_div]

theorem densityMany {I : Type} (f : I → Set (Places K)) (d : ℝ)
    (each : ∀ i,(f i).HasDirichletDensity d)
    (dis : ∀ i j, i ≠ j → Disjoint (f i) (f j)) (u : Finset I) :
    (⋃ i ∈ u,f i).HasDirichletDensity (u.card*d) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact hasDirichletDensity_zero_of_finite Set.finite_empty
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply addDensity _ (each i) ih
    exact Set.disjoint_iUnion_right.mpr (fun j => Set.disjoint_iUnion_right.mpr
      (fun hj => dis i j (fun eq => hi (eq.symm ▸ hj))))

theorem largeMeet {S T : Set (Places K)} {a b : ℝ} (s : S.HasDirichletDensity a)
    (t : T.HasDirichletDensity b) (gt : 1 < a+b) : (S ∩ T).Infinite := by
  intro fin
  have td : (T \ S).HasDirichletDensity b := by
    refine (hasDirichletDensity_iff_of_subset_of_isBoundedUnder Set.sdiff_subset
      (isBoundedUnder_primeIdealZetaSum_of_finite (fin.subset ?_)) b).mpr t
    exact fun v hv => ⟨Classical.byContradiction (fun h => hv.2 ⟨hv.1,h⟩),hv.1⟩
  have e := addDensity (Set.disjoint_sdiff_right) s td
  have un := hasDirichletDensity_univ (K:=K)
  unfold Set.HasDirichletDensity at e un
  apply gt.not_ge
  apply le_of_tendsto_of_tendsto e un
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_le_div_of_nonneg_right (primeIdealZetaSum_mono (Set.subset_univ _) hr)
    (Set.univ.primeIdealZetaSum_nonneg r)

variable (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
theorem densityWitness {S : Set (Places K)} {δ : ℝ} (hd : S.HasDirichletDensity δ)
    (high : 1-((p:ℝ)-1)/p^2<δ) (B : Finset (Places K)) (a b : globalChars p K B)
    (g : GalS K B) (nz : b.val g ≠ 0) :
    {v : Places K | v∈S ∧ v∉B ∧ (frobeniusValue τ B v a = 0 ↔ a.val g = 0) ∧
      frobeniusValue τ B v b ≠ 0}.Infinite := by
  classical
  let q := (ideleChar a).prod (ideleChar b)
  let Q := q.rangeRestrict
  have c : Continuous q := (continuousIdele a).prodMk (continuousIdele b)
  have op : IsOpen (Q.ker : Set (IdeleGroup K)) := by
    have eq : Q.ker = q.ker := by
      ext x
      exact ⟨fun h => congrArg Subtype.val (show Q x=1 from h),fun h => Subtype.ext h⟩
    rw [eq,MonoidHom.coe_ker]
    exact (isOpen_discrete {1}).preimage c
  have diag : (diagonal K).range ≤ Q.ker := by
    rw [← IdeleClassGroup.ker_mk]
    intro x hx
    change IdeleClassGroup.mk K x = 1 at hx
    change Q x=1
    apply Subtype.ext
    change (ideleChar a x,ideleChar b x)=(1,1)
    simp only [ideleChar,MonoidHom.comp_apply,hx,map_one]
  obtain ⟨σ,rfl⟩ := (restrictionQuotient K B).surjective g
  let u := AlgEquiv.restrictNormalHom (maximalAbelianExtension K (SeparableClosure K)) σ
  obtain ⟨y,hy⟩ := artinMap_surjective u
  obtain ⟨z,rfl⟩ := IdeleClassGroup.mk_surjective K y
  have val (x : globalChars p K B) : ideleChar x z = charHom x (restrictionS K (SeparableClosure K) B σ) := by
    change abChar x (artinMap K (SeparableClosure K) (IdeleClassGroup.mk K z)) = _
    rw [hy];exact abCharSpec x σ

  let f (i : (ZMod p)ˣ) := {v : Places K | ∀ π : (v.adicCompletion K)ˣ, Valued.v (π : v.adicCompletion K) =
        WithZero.exp (-1 : ℤ) → Q (finiteEmbedding v π) = Q (z ^ i.val.val)}
  have eq (i : (ZMod p)ˣ) (v : Places K) (hv : v ∈ f i) :
      q (finiteEmbedding v (GroundTheory.ProfCoh.localUniformizer v)) = q z ^ i.val.val := by
    rw [← map_pow]
    exact congrArg Subtype.val (hv _ (GroundTheory.ProfCoh.valued_localUniformizer v))
  have rel (x : globalChars p K B) (i : (ZMod p)ˣ) :
      (ideleChar x z ^ i.val.val).toAdd = i.val * x.val (restrictionS K (SeparableClosure K) B σ) := by
    rw [val,← map_pow]
    exact charPow x _ i.val
  have dis (i j : (ZMod p)ˣ) (h : i≠j) : Disjoint (f i) (f j) := by
    apply Set.disjoint_left.mpr
    intro v hi hj
    have ee := congrArg Prod.snd ((eq i v hi).symm.trans (eq j v hj))
    apply h
    apply Units.ext
    apply mul_right_cancel₀ nz
    rw [← rel b i,← rel b j]
    exact congrArg Multiplicative.toAdd ee
  have many := densityMany f (1/(Nat.card q.range:ℝ))
    (fun i => hasDirichletDensity_setOf_map_eq Q op diag q.rangeRestrict_surjective _) dis Finset.univ
  have pos : 0 < Nat.card q.range := Nat.card_pos
  have prime : p.Prime := Fact.out
  have le : (Nat.card q.range:ℝ) ≤ p^2 := by
    have lt := Nat.card_le_card_of_injective (Subtype.val : q.range → _) Subtype.val_injective
    have h : Nat.card (Multiplicative (ZMod p)) = p := by
      change Nat.card (ZMod p) = p
      rw [Nat.card_eq_fintype_card,ZMod.card]
    rw [Nat.card_prod,h,← sq] at lt
    exact_mod_cast lt
  have gt : 1 < δ + ((Finset.univ : Finset (ZMod p)ˣ).card:ℝ) * (1/(Nat.card q.range:ℝ)) := by
    rw [Finset.card_univ,Fintype.card_units,ZMod.card,Nat.cast_sub prime.one_le,Nat.cast_one,mul_one_div]
    have po : (1:ℝ) ≤ p := by exact_mod_cast prime.one_le
    linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr po) (show (0:ℝ)<Nat.card q.range by positivity) le]
  apply ((largeMeet hd many gt).sdiff B.finite_toSet).mono
  rintro v ⟨⟨vs,mem⟩,vb⟩
  obtain ⟨i,rest⟩ := Set.mem_iUnion.mp mem
  obtain ⟨_,hi⟩ := Set.mem_iUnion.mp rest
  have e := eq i v hi
  have h1 := (uniformizerComparison a v vb τ).symm.trans (congrArg Prod.fst e)
  have h2 := (uniformizerComparison b v vb τ).symm.trans (congrArg Prod.snd e)
  refine ⟨vs,vb,?_,?_⟩
  · have same := (congrArg Multiplicative.toAdd h1).trans (rel a i)
    change frobeniusValue τ B v a = _ at same
    rw [same,mul_eq_zero,or_iff_right i.ne_zero]
  · have same := (congrArg Multiplicative.toAdd h2).trans (rel b i)
    change frobeniusValue τ B v b = _ at same
    rw [same]
    exact mul_ne_zero i.ne_zero nz

theorem densityRank {S : Set (Places K)} {δ : ℝ} (hd : S.HasDirichletDensity δ)
    (high : 1-((p:ℝ)-1)/p^2<δ) : rankTwoConditions (p:=p) τ S := by
  intro B _ _
  constructor
  · intro a b ha hb
    obtain ⟨g,ua,ub⟩ := twoNonzero a b ha hb
    apply (densityWitness τ hd high B a b g ub).mono
    exact fun v h => ⟨h.1,h.2.1,mt h.2.2.1.mp ua,h.2.2.2⟩
  · intro a b ha hb
    obtain ⟨g,ua,ub⟩ := kernelWitness a b ha hb
    apply (densityWitness τ hd high B a b g ub).mono
    exact fun v h => ⟨h.1,h.2.1,h.2.2.1.mpr ua,h.2.2.2⟩

theorem manuscriptDensity [DecidableEq (Places K)] (par : Odd p ∨ IsTotallyComplex K) (roots : hasRoots K p)
    (S : Set (Places K)) (base : ↑(primesOverP K p) ⊆ S)
    {δ : ℝ} (hd : S.HasDirichletDensity δ) (high : 1-((p:ℝ)-1)/p^2<δ) :
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ :=
  theorem14 par roots (fun v => choices K (.inl v)) S base (densityRank _ hd high)
end PhaseSeventeen
#check @PhaseSeventeen.addDensity
#print axioms PhaseSeventeen.addDensity
#check @PhaseSeventeen.densityMany
#print axioms PhaseSeventeen.densityMany
#check @PhaseSeventeen.largeMeet
#print axioms PhaseSeventeen.largeMeet
#check @PhaseSeventeen.densityWitness
#print axioms PhaseSeventeen.densityWitness
#check @PhaseSeventeen.densityRank
#print axioms PhaseSeventeen.densityRank
#check @PhaseSeventeen.manuscriptDensity
#print axioms PhaseSeventeen.manuscriptDensity
