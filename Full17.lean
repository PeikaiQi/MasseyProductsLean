import Idele17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.LocalField GroundTheory.Global GroundTheory.Global.IdeleGroup TauCeti TauCeti.RestrictedRamification MasseyResearch NumberField
namespace PhaseSeventeen
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
local notation "M" => Multiplicative (ZMod p)
theorem simultaneousFrob (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (B : Finset (Places K)) (a b : globalChars p K B) (g : GalS K B) :
    {v : Places K | v∉B ∧ frobeniusValue τ B v a = a.val g ∧ frobeniusValue τ B v b = b.val g}.Infinite := by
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
  have hd := hasDirichletDensity_setOf_map_eq Q op diag q.rangeRestrict_surjective (Q z)
  intro fin
  have hz := hasDirichletDensity_zero_of_finite ((B.finite_toSet.union fin).subset
    (show {v : Places K | ∀ π : (v.adicCompletion K)ˣ, Valued.v (π : v.adicCompletion K) =
        WithZero.exp (-1 : ℤ) → Q (finiteEmbedding v π) = Q z} ⊆ _ from by
      intro v h
      by_cases hv : v∈B
      · exact Or.inl hv
      have eq : q (finiteEmbedding v (GroundTheory.ProfCoh.localUniformizer v)) = q z :=
        congrArg Subtype.val (h _ (GroundTheory.ProfCoh.valued_localUniformizer v))
      refine Or.inr ⟨hv,?_,?_⟩
      · exact (uniformizerComparison a v hv τ).symm.trans ((congrArg Prod.fst eq).trans (val a))
      · exact (uniformizerComparison b v hv τ).symm.trans ((congrArg Prod.snd eq).trans (val b))))
  have bad : 1 / (Nat.card q.range : ℝ) = 0 := tendsto_nhds_unique hd hz
  have pos : 0 < Nat.card q.range := Nat.card_pos
  exact (ne_of_gt (by positivity : 0 < 1 / (Nat.card q.range : ℝ))) bad

variable {G : Type} [Group G] [TopologicalSpace G]
theorem nonzeroAt (a : scalarChars p G) (ha : a ≠ 0) : ∃ g, a.val g ≠ 0 := by
  by_contra none
  exact ha (Subtype.ext (funext (fun g => Classical.byContradiction (fun z => none ⟨g,z⟩))))
theorem twoNonzero (a b : scalarChars p G) (ha : a≠0) (hb : b≠0) :
    ∃ g, a.val g≠0 ∧ b.val g≠0 := by
  obtain ⟨u,hu⟩ := nonzeroAt a ha
  obtain ⟨v,hv⟩ := nonzeroAt b hb
  by_cases h : b.val u=0
  · by_cases t : a.val v=0
    · exact ⟨u*v,by rw [a.property.2,t,add_zero];exact hu, by rw [b.property.2,h,zero_add];exact hv⟩
    · exact ⟨v,t,hv⟩
  · exact ⟨u,hu,h⟩

theorem charPow (x : scalarChars p G) (u : G) (t : ZMod p) : x.val (u ^ t.val)=t*x.val u := by
  have e : x.val (u ^ t.val)=t.val • x.val u := congrArg Multiplicative.toAdd ((charHom x).map_pow u t.val)
  rw [e,nsmul_eq_mul,ZMod.natCast_zmod_val]

theorem kernelWitness (a b : scalarChars p G) (ha : a≠0) (hb : b ∉ Submodule.span (ZMod p) {a}) :
    ∃ g, a.val g = 0 ∧ b.val g ≠ 0 := by
  obtain ⟨u,hu⟩ := nonzeroAt a ha
  by_contra none
  apply hb
  refine Submodule.mem_span_singleton.mpr ⟨b.val u/a.val u,?_⟩
  apply Subtype.ext;funext g
  let t := a.val g / a.val u
  have e : a.val (u ^ t.val) = a.val g := (charPow a u t).trans (div_mul_cancel₀ _ hu)
  have z : a.val ((u ^ t.val)⁻¹ * g) = 0 := by
    change charHom a _ = 1
    rw [map_mul,map_inv,inv_mul_eq_one]
    exact congrArg Multiplicative.ofAdd e
  have bz : charHom b ((u ^ t.val)⁻¹ * g)=1 :=
    show b.val ((u ^ t.val)⁻¹ * g)=0 from Classical.byContradiction (fun h => none ⟨_,z,h⟩)
  rw [map_mul,map_inv,inv_mul_eq_one] at bz
  change b.val (u ^ t.val)=b.val g at bz
  change b.val u / a.val u * a.val g = b.val g
  rw [← bz,charPow]
  unfold t;ring

theorem fullDetection (e : placeEmbeddings K) :
    rankTwoConditions (p:=p) (fun v => e (.inl v)) Set.univ := by
  intro B _ _
  constructor
  · intro a b ha hb
    obtain ⟨g,ua,ub⟩ := twoNonzero a b ha hb
    apply (simultaneousFrob (fun v => e (.inl v)) B a b g).mono
    rintro v ⟨hv,h1,h2⟩
    exact ⟨trivial,hv,h1.symm ▸ ua,h2.symm ▸ ub⟩
  · intro a b ha hb
    obtain ⟨g,ua,ub⟩ := kernelWitness a b ha hb
    apply (simultaneousFrob (fun v => e (.inl v)) B a b g).mono
    rintro v ⟨hv,h1,h2⟩
    exact ⟨trivial,hv,h1.trans ua,h2.symm ▸ ub⟩

theorem theoremA {F : FiniteSubfield} [DecidableEq (Places F.1)] (e : placeEmbeddings F.1)
    (par : Odd p ∨ IsTotallyComplex F.1) (roots : hasRoots F.1 p)
    (B : Finset (Places F.1)) (above : primesOverP F.1 p ⊆ B) :
    uniformConclusion (p:=p) B Set.univ ∧ PhaseSixteen.boundedCommon p B Set.univ :=
  ⟨manuscriptQuantitative e par Set.univ roots (Set.subset_univ _) (fullDetection e) B above (Set.subset_univ _),
    (remark95 e par Set.univ roots (fullDetection e) B above (Set.subset_univ _)).2⟩
end PhaseSeventeen
#check @PhaseSeventeen.simultaneousFrob
#print axioms PhaseSeventeen.simultaneousFrob
#check @PhaseSeventeen.twoNonzero
#print axioms PhaseSeventeen.twoNonzero
#check @PhaseSeventeen.kernelWitness
#print axioms PhaseSeventeen.kernelWitness
#check @PhaseSeventeen.fullDetection
#print axioms PhaseSeventeen.fullDetection
#check @PhaseSeventeen.theoremA
#print axioms PhaseSeventeen.theoremA
