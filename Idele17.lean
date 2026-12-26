import Quantitative17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup GroundTheory.LocalField.Abstract ValuativeRel
open TauCeti TauCeti.RestrictedRamification MasseyResearch NumberField
namespace PhaseSeventeen
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {B : Set (Places K)}
local notation "M" => Multiplicative (ZMod p)
local notation "Eab" => maximalAbelianExtension K (SeparableClosure K)
def abChar (a : globalChars p K B) : Gal(Eab/K) →* M :=
  GroundTheory.ProfCoh.charAb (K:=K) (Ω:=SeparableClosure K) (S:=B) (charHom a)

theorem abCharSpec (a : globalChars p K B) (g : AbsoluteGaloisGroup K) :
    abChar a (AlgEquiv.restrictNormalHom Eab g) = charHom a (restrictionS K (SeparableClosure K) B g) :=
  GroundTheory.ProfCoh.charAb_restrictNormalHom (K:=K) (Ω:=SeparableClosure K) (S:=B) (charHom a) g

theorem abCharContinuous (a : globalChars p K B) : Continuous (abChar a) := by
  let r : AbsoluteGaloisGroup K →* Gal(Eab/K) := AlgEquiv.restrictNormalHom Eab
  have c : Continuous r := InfiniteGalois.restrictNormalHom_continuous _
  have q := c.isClosedMap.isQuotientMap c (AlgEquiv.restrictNormalHom_surjective _)
  apply q.continuous_iff.mpr
  rw [show abChar a ∘ r = charHom a ∘ restrictionS K (SeparableClosure K) B from funext (abCharSpec a)]
  exact (charHom a).continuous.comp (restrictionS K (SeparableClosure K) B).continuous

def ideleChar (a : globalChars p K B) : IdeleGroup K →* M :=
  ((abChar a).comp (artinMap K (SeparableClosure K))).comp (IdeleClassGroup.mk K)
theorem continuousIdele (a : globalChars p K B) : Continuous (ideleChar a) :=
  ((abCharContinuous a).comp continuous_artinMap).comp (IdeleClassGroup.continuous_mk K)

open GroundTheory.ProfCoh in
theorem uniformizerComparison (a : globalChars p K B)
    (v : Places K) (outside : v∉B)
    (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    ideleChar a (finiteEmbedding v (localUniformizer v)) = Multiplicative.ofAdd (frobeniusValue τ B v a) := by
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
    (charHom a) v ι (localUniformizer v) (g:=g) (liftNormal_localArtinMap_apply v (localUniformizer v))
  rw [decompHomS_eq,MonoidHom.comp_apply,comp] at eq
  refine (eq.trans (congrArg (charHom a) (show localToGaloisGroupS K B v (τ v) z = localToGaloisGroupS K B v (τ v) (frob F) from ?_)))
  change localToGaloisGroupS K B v (τ v) z = localToGaloisGroupS K B v (τ v) (frob F)
  apply inv_mul_eq_one.mp
  rw [← map_inv,← map_mul]
  apply localToGaloisGroupS_eq_one_of_mem_inertia K outside
  have e : (degreeMap F).ker = inertia F := ker_unramifiedDegree
  rw [← e]
  change degreeMap F (z⁻¹ * frob F) = 1
  rw [map_mul,map_inv,deg,degreeFrob,inv_mul_cancel]

end
end PhaseSeventeen
#check @PhaseSeventeen.abCharSpec
#print axioms PhaseSeventeen.abCharSpec
#check @PhaseSeventeen.abCharContinuous
#print axioms PhaseSeventeen.abCharContinuous
#check @PhaseSeventeen.continuousIdele
#print axioms PhaseSeventeen.continuousIdele
#check @PhaseSeventeen.uniformizerComparison
#print axioms PhaseSeventeen.uniformizerComparison
