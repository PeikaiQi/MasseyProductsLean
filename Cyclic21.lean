import Results21
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup GroundTheory.LocalField.Abstract ValuativeRel
open TauCeti TauCeti.RestrictedRamification MasseyResearch NumberField
open PhaseSeventeen
namespace MasseyProducts
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [NeZero p] {B : Set (Places K)}
local notation "M" => Multiplicative (ZMod p)
local notation "Eab" => maximalAbelianExtension K (SeparableClosure K)
def abChar (a : GalS K B →ₜ* M) : Gal(Eab/K) →* M :=
  GroundTheory.ProfCoh.charAb (K:=K) (Ω:=SeparableClosure K) (S:=B) a

theorem abCharSpec (a : GalS K B →ₜ* M) (g : AbsoluteGaloisGroup K) :
    abChar a (AlgEquiv.restrictNormalHom Eab g) = a (restrictionS K (SeparableClosure K) B g) :=
  GroundTheory.ProfCoh.charAb_restrictNormalHom (K:=K) (Ω:=SeparableClosure K) (S:=B) a g

theorem abCharContinuous (a : GalS K B →ₜ* M) : Continuous (abChar a) := by
  let r : AbsoluteGaloisGroup K →* Gal(Eab/K) := AlgEquiv.restrictNormalHom Eab
  have c : Continuous r := InfiniteGalois.restrictNormalHom_continuous _
  have q := c.isClosedMap.isQuotientMap c (AlgEquiv.restrictNormalHom_surjective _)
  apply q.continuous_iff.mpr
  rw [show abChar a ∘ r = a ∘ restrictionS K (SeparableClosure K) B from funext (abCharSpec a)]
  exact a.continuous.comp (restrictionS K (SeparableClosure K) B).continuous

def ideleChar (a : GalS K B →ₜ* M) : IdeleGroup K →* M :=
  ((abChar a).comp (artinMap K (SeparableClosure K))).comp (IdeleClassGroup.mk K)
theorem continuousIdele (a : GalS K B →ₜ* M) : Continuous (ideleChar a) :=
  ((abCharContinuous a).comp continuous_artinMap).comp (IdeleClassGroup.continuous_mk K)

open GroundTheory.ProfCoh in
theorem uniformizerComparison (a : GalS K B →ₜ* M)
    (v : Places K) (outside : v∉B)
    (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    ideleChar a (finiteEmbedding v (localUniformizer v)) = a (localToGaloisGroupS K B v (τ v) (frob (v.adicCompletion K))) := by
  let F := v.adicCompletion K
  let c := IsAlgClosure.equiv F (SeparableClosure F) (AlgebraicClosure F)
  let ι := (c.toAlgHom.restrictScalars K).comp (τ v)
  let g := (localArtinMap F (AlgebraicClosure F) (localUniformizer v)).liftNormal (AlgebraicClosure F)
  let z := c.trans (g.trans c.symm)
  have gc (t) : c (z t) = g (c t) := c.apply_symm_apply _
  have deg : degreeMap F z = Multiplicative.ofAdd 1 := by
    apply (unramifiedDegree_eq_ofAdd_one_iff z).mpr
    intro t ht
    have mem : c t ∈ unramifiedRoots F (AlgebraicClosure F) := by
      obtain ⟨m,hm,eq⟩ := mem_unramifiedRoots_iff.mp ht
      exact mem_unramifiedRoots_iff.mpr ⟨m,hm,by rw [← map_pow,eq,map_one]⟩
    apply c.injective
    rw [gc,map_pow]
    exact (unramifiedDegree_eq_ofAdd_one_iff g).mp
      (unramifiedDegree_liftNormal_localArtinMap_localUniformizer v) _ mem
  have comp : decompHom F ι g = absoluteGaloisGroupMap (τ v) z := by
    apply AlgEquiv.ext;intro y;apply ι.injective
    refine (decompHom_apply ι g y).trans ?_
    change g (c (τ v y)) = c (τ v (absoluteGaloisGroupMap (τ v) z y))
    rw [absoluteGaloisGroupMap_commutes,gc]
  have eq := charToSIdelePos_finiteEmbedding (K:=K) (Ω:=SeparableClosure K) (S:=B)
    a v ι (localUniformizer v) (g:=g) (liftNormal_localArtinMap_apply v (localUniformizer v))
  rw [decompHomS_eq,MonoidHom.comp_apply,comp] at eq
  refine (eq.trans (congrArg a (show localToGaloisGroupS K B v (τ v) z = localToGaloisGroupS K B v (τ v) (frob F) from ?_)))
  change localToGaloisGroupS K B v (τ v) z = localToGaloisGroupS K B v (τ v) (frob F)
  apply inv_mul_eq_one.mp
  rw [← map_inv,← map_mul]
  apply localToGaloisGroupS_eq_one_of_mem_inertia K outside
  have e : (degreeMap F).ker = inertia F := ker_unramifiedDegree
  rw [← e]
  change degreeMap F (z⁻¹ * (PhaseSeventeen.frob F)) = 1
  rw [map_mul,map_inv,deg,degreeFrob,inv_mul_cancel]



open Filter GroundTheory.ProfCoh
theorem cyclicHits {F : Type} [Field F] [NumberField F] [Algebra F K]
    (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (q : AbsoluteGaloisGroup K →ₜ* M) (g : AbsoluteGaloisGroup K) :
    {v : Places K | v∈degreeOnePrimes F K ∧ q (frobAbs τ v)=q g}.Infinite := by
  classical
  obtain ⟨B,_,t,ct,ht⟩ := descendPrimitive ∅ q q.continuous
  have sur : Function.Surjective (stageProj B) := (restrictionQuotient K _).surjective
  have mul (x y) : t (x*y)=t x*t y := by
    obtain ⟨x,rfl⟩ := sur x
    obtain ⟨y,rfl⟩ := sur y
    rw [← map_mul,ht,ht,ht,map_mul]
  let a : GalS K B →ₜ* M := ⟨MonoidHom.mk' t mul,ct⟩
  have back (x) : a (stageProj B x)=q x := ht x
  let r := ideleChar a
  let Q := r.rangeRestrict
  have op : IsOpen (Q.ker : Set (IdeleGroup K)) := by
    have eq : Q.ker = r.ker := by
      ext x
      exact ⟨fun h => congrArg Subtype.val (show Q x=1 from h),fun h => Subtype.ext h⟩
    rw [eq,MonoidHom.coe_ker]
    exact (isOpen_discrete {1}).preimage (continuousIdele a)
  have diag : (diagonal K).range ≤ Q.ker := by
    rw [← IdeleClassGroup.ker_mk]
    intro x hx
    change IdeleClassGroup.mk K x = 1 at hx
    change Q x=1
    apply Subtype.ext
    change ideleChar a x=1
    simp only [ideleChar,MonoidHom.comp_apply,hx,map_one]
  obtain ⟨y,hy⟩ := artinMap_surjective (AlgEquiv.restrictNormalHom Eab g)
  obtain ⟨z,rfl⟩ := IdeleClassGroup.mk_surjective K y
  have val : r z=q g := by
    change abChar a (artinMap K (SeparableClosure K) (IdeleClassGroup.mk K z)) = _
    rw [hy,abCharSpec];exact back g
  have hd := hasDirichletDensity_setOf_map_eq Q op diag r.rangeRestrict_surjective (Q z)
  have hd' := (hasDirichletDensity_inter_degreeOnePrimes_iff F _ _).mpr hd
  intro fin
  have hz := hasDirichletDensity_zero_of_finite ((B.finite_toSet.union fin).subset
    (show ({v : Places K | ∀ π : (v.adicCompletion K)ˣ, Valued.v (π : v.adicCompletion K) =
        WithZero.exp (-1 : ℤ) → Q (finiteEmbedding v π) = Q z} ∩ degreeOnePrimes F K) ⊆ _ from by
      rintro v ⟨h,hv⟩
      by_cases vb : v∈B
      · exact Or.inl vb
      have eq : r (finiteEmbedding v (localUniformizer v)) = r z :=
        congrArg Subtype.val (h _ (valued_localUniformizer v))
      exact Or.inr ⟨hv,(back _).symm.trans ((uniformizerComparison a v vb τ).symm.trans (eq.trans val))⟩))
  have bad : 1 / (Nat.card r.range : ℝ)=0 := tendsto_nhds_unique hd' hz
  exact (by have := Nat.card_pos (α:=r.range);positivity : 0 < 1 / (Nat.card r.range : ℝ)).ne' bad
end
end MasseyProducts
#check @MasseyProducts.abCharSpec
#print axioms MasseyProducts.abCharSpec
#check @MasseyProducts.abCharContinuous
#print axioms MasseyProducts.abCharContinuous
#check @MasseyProducts.continuousIdele
#print axioms MasseyProducts.continuousIdele
#check @MasseyProducts.uniformizerComparison
#print axioms MasseyProducts.uniformizerComparison
#check @MasseyProducts.cyclicHits
#print axioms MasseyProducts.cyclicHits
