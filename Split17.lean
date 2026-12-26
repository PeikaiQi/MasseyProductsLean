import Norm17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.LocalField NumberField IsDedekindDomain GroundTheory.Global.SemiLocal TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification MasseyResearch GroundTheory.ProfCoh
namespace PhaseSeventeen
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem splitLocal (L : fieldStage K) (w : Places L) (v : Places K)
    [lies : w.asIdeal.LiesOver v.asIdeal] (h : SplitsCompletely L v) :
    ∃ π : (w.adicCompletion L)ˣ,Valued.v (π : w.adicCompletion L) = WithZero.exp (-1 : ℤ) ∧
      ideleNorm K L (finiteEmbedding w π) = finiteEmbedding v (localUniformizer v) := by
  let F := v.adicCompletion K
  let D := w.adicCompletion L
  let u := localUniformizer v
  let π := Units.map (algebraMap F D).toMonoidHom u
  obtain ⟨hr,hi⟩ := h w lies
  have dim : Module.finrank F D = 1 := by
    rw [finrank_eq_ramificationIdx_mul_inertiaDeg L v w,hr,hi,mul_one]
  refine ⟨π,?_,?_⟩
  · change Valued.v (algebraMap F D (u : F)) = _
    rw [valued_algebraMap_completion v w,hr,pow_one,valued_localUniformizer]
  have he : normUnits F D π = u := by
    apply Units.ext
    change Algebra.norm F (algebraMap F D (u : F)) = (u : F)
    rw [Algebra.norm_algebraMap,dim,pow_one]
  rw [ideleNorm_finiteEmbedding]
  have hw := (AdeleBaseChange.below_eq_iff w v).mpr lies
  subst v
  rw [he]

theorem splitAbove (L : fieldStage K) {X : Set (Places K)} (fin : X.Finite) :
    (primesAbove L ({v : Places K | SplitsCompletely L v} \ X)).HasDirichletDensity 1 := by
  have td : ({v : Places K | SplitsCompletely L v} \ X).HasDirichletDensity (1/(Module.finrank K L:ℝ)) := by
    refine (hasDirichletDensity_iff_of_subset_of_isBoundedUnder Set.sdiff_subset
      (isBoundedUnder_primeIdealZetaSum_of_finite (fin.subset ?_)) _).mpr (hasDirichletDensity_setOf_splitsCompletely K L)
    exact fun v hv => Classical.byContradiction (fun h => hv.2 ⟨hv.1,h⟩)
  have d := (hasDirichletDensity_primesAbove_iff (L:=L) (fun _ hv => hv.1) _).mpr td
  have hn : (Module.finrank K L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=K) (M:=L)).ne'
  rwa [mul_one_div_cancel hn] at d

variable (L : fieldStage K) (dis : L.toIntermediateField ⊓ maximalPExtension K p = ⊥)
include dis in
theorem splitSimultaneous (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (B : Finset (Places K)) (a b : globalChars p K B) (g : GalS K B) :
    {v : Places K | SplitsCompletely L v ∧ v∉B ∧ frobeniusValue τ B v a = a.val g ∧ frobeniusValue τ B v b = b.val g}.Infinite := by
  classical

  let cpair := ((abChar a).comp (artinMap K (SeparableClosure K))).prod ((abChar b).comp (artinMap K (SeparableClosure K)))
  let q := (ideleChar a).prod (ideleChar b)
  let r := q.comp (ideleNorm K L)
  let Q := r.rangeRestrict
  have c : Continuous r := ((continuousIdele a).prodMk (continuousIdele b)).comp continuous_ideleNorm
  have op : IsOpen (Q.ker : Set (IdeleGroup L)) := by
    have eq : Q.ker = r.ker := by
      ext x
      exact ⟨fun h => congrArg Subtype.val (show Q x=1 from h),fun h => Subtype.ext h⟩
    rw [eq,MonoidHom.coe_ker]
    exact (isOpen_discrete {1}).preimage c
  have diag : (diagonal L).range ≤ Q.ker := by

    rintro _ ⟨l,rfl⟩
    change Q _ = 1
    apply Subtype.ext
    change q (ideleNorm K L (diagonal L l)) = 1
    rw [ideleNorm_diagonal]
    have hw : IdeleClassGroup.mk K (diagonal K (Units.map (Algebra.norm K) l))=1 := by
      rw [← MonoidHom.mem_ker,IdeleClassGroup.ker_mk]
      exact ⟨_,rfl⟩
    exact (congrArg cpair hw).trans (map_one _)
  obtain ⟨σ,rfl⟩ := (restrictionQuotient K B).surjective g
  let u := AlgEquiv.restrictNormalHom (maximalAbelianExtension K (SeparableClosure K)) σ
  obtain ⟨y,hy⟩ := artinMap_surjective u
  obtain ⟨z,rfl⟩ := IdeleClassGroup.mk_surjective K y
  have val (x : globalChars p K B) : ideleChar x z = charHom x (restrictionS K (SeparableClosure K) B σ) := by
    change abChar x (artinMap K (SeparableClosure K) (IdeleClassGroup.mk K z)) = _
    rw [hy];exact abCharSpec x σ

  obtain ⟨x,hx⟩ := normPair L dis cpair z
  have hd := hasDirichletDensity_setOf_map_eq Q op diag r.rangeRestrict_surjective (Q x)
  intro fin
  have d := splitAbove L (B.finite_toSet.union fin)
  have hp : 0<Nat.card r.range := Nat.card_pos
  obtain ⟨w,hw,hs⟩ := (largeMeet d hd (by simpa using (show 0<1/(Nat.card r.range:ℝ) by positivity))).nonempty
  let v := w.under (𝓞 K)
  haveI lies : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have spl : SplitsCompletely L v := hw.1
  have vb : v∉B := fun h => hw.2 (Or.inl h)
  obtain ⟨π,hπ,nπ⟩ := splitLocal L w v spl
  have eq : q (finiteEmbedding v (localUniformizer v)) = q z := by
    rw [← nπ]
    exact (congrArg Subtype.val (hs π hπ)).trans hx
  apply hw.2
  refine Or.inr ⟨spl,vb,?_,?_⟩
  · exact (uniformizerComparison a v vb τ).symm.trans ((congrArg Prod.fst eq).trans (val a))
  · exact (uniformizerComparison b v vb τ).symm.trans ((congrArg Prod.snd eq).trans (val b))

include dis in
theorem splitDetection (e : placeEmbeddings K) (S : Set (Places K)) (contain : {v : Places K | SplitsCompletely L v} ⊆ S) :
    rankTwoConditions (p:=p) (fun v => e (.inl v)) S := by
  intro B _ _
  constructor
  · intro a b ha hb
    obtain ⟨g,ua,ub⟩ := twoNonzero a b ha hb
    apply (splitSimultaneous L dis (fun v => e (.inl v)) B a b g).mono
    rintro v ⟨hs,hv,h1,h2⟩
    exact ⟨contain hs,hv,h1.symm ▸ ua,h2.symm ▸ ub⟩
  · intro a b ha hb
    obtain ⟨g,ua,ub⟩ := kernelWitness a b ha hb
    apply (splitSimultaneous L dis (fun v => e (.inl v)) B a b g).mono
    rintro v ⟨hs,hv,h1,h2⟩
    exact ⟨contain hs,hv,h1.trans ua,h2.symm ▸ ub⟩


include dis in
theorem splittingVanishing [DecidableEq (Places K)] (par : Odd p ∨ IsTotallyComplex K) (roots : hasRoots K p)
    (S : Set (Places K)) (base : ↑(primesOverP K p) ⊆ S)
    (contain : {v : Places K | SplitsCompletely L v} ⊆ S) :
    {v : Places K | SplitsCompletely L v}.HasDirichletDensity (1/(Module.finrank K L:ℝ)) ∧
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ :=
  ⟨hasDirichletDensity_setOf_splitsCompletely K L,
    theorem14 par roots _ S base (splitDetection L dis (choices K) S contain)⟩
end
end PhaseSeventeen
#check @PhaseSeventeen.splitLocal
#print axioms PhaseSeventeen.splitLocal
#check @PhaseSeventeen.splitAbove
#print axioms PhaseSeventeen.splitAbove
#check @PhaseSeventeen.splitSimultaneous
#print axioms PhaseSeventeen.splitSimultaneous
#check @PhaseSeventeen.splitDetection
#print axioms PhaseSeventeen.splitDetection
#check @PhaseSeventeen.splittingVanishing
#print axioms PhaseSeventeen.splittingVanishing
