import Local17
import GroundTheory.LocalFields.LocalReciprocityUniversal
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.LocalField GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger ValuativeRel TauCeti MasseyResearch
noncomputable section
namespace PhaseSeventeen
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    {p : ℕ} [Fact p.Prime]
local notation "Ω" => SeparableClosure K
local notation "G" => AbsoluteGaloisGroup K
local notation "A" => TopologicalAbelianization (AbsoluteGaloisGroup K)
local notation "recip" => localReciprocityLimit K Ω

theorem unitTest (hp : (p : 𝓀[K]) ≠ 0) :
    ∃ u : 𝒪[K]ˣ, ∀ x : Kˣ →* Multiplicative (ZMod p), x (unitsIncl K u)=1 →
      ∀ t, x (unitsIncl K t)=1 := by
  obtain ⟨g,hg⟩ := (IsCyclic.exists_generator : ∃ g : 𝓀[K]ˣ, ∀ x, x ∈ Subgroup.zpowers g)
  obtain ⟨u,hu⟩ := unitsToResidue_surjective (K:=K) g
  refine ⟨u,fun x hx t => ?_⟩
  obtain ⟨i,hi⟩ := hg (unitsToResidue K t)
  change g ^ i = unitsToResidue K t at hi
  have hm : t / u ^ i ∈ unitFiltration K 1 := by
    rw [← ker_unitsToResidue, MonoidHom.mem_ker,map_div,map_zpow,hu,hi,div_self']
  obtain ⟨a,ha⟩ := unitFiltration_one_le_range_pow (K:=K) hp hm
  change a ^ p = t / u ^ i at ha
  have h := congrArg (fun z => x (unitsIncl K z)) ha
  simp only [map_pow,map_div,map_zpow,hx,one_zpow,div_one] at h
  rw [← h]
  apply Multiplicative.toAdd.injective
  change p • (x (unitsIncl K a)).toAdd = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]

theorem abelianLift (x : scalarChars p G) :
    ∃ f : A →* Multiplicative (ZMod p), Continuous f ∧ ∀ g : G, f g = charHom x g := by
  have sub : (commutator G).topologicalClosure ≤ (charHom x).toMonoidHom.ker :=
    Subgroup.topologicalClosure_minimal _
      (commutator_le_ker_of_isMulCommutative (charHom x).toMonoidHom)
      (isClosed_singleton.preimage (charHom x).continuous)
  let f := QuotientGroup.lift _ (charHom x).toMonoidHom sub
  refine ⟨f,?_,fun _ => rfl⟩
  apply (QuotientGroup.isQuotientMap_mk (commutator G).topologicalClosure).continuous_iff.mpr
  exact (charHom x).continuous

theorem tameLocal (hp : (p : 𝓀[K]) ≠ 0) :
    ∃ t : G, ∀ x : scalarChars p G, x.val t = 0 → ∀ g ∈ inertia K, x.val g = 0 := by
  obtain ⟨u,hu⟩ := unitTest hp
  obtain ⟨t,ht⟩ := QuotientGroup.mk_surjective (recip (unitsIncl K u))
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let b := uniformizerUnit hπ
  obtain ⟨w,hw⟩ := QuotientGroup.mk_surjective (recip b)
  let P : ℕ+ := ⟨p,(Fact.out : p.Prime).pos⟩
  let pr : ℤ̂ →+* ZMod p := proj P
  let d : scalarChars p G := ⟨fun g => pr (unramifiedDegree K Ω g).toAdd,
    (show Continuous pr from continuous_proj P).comp (show Continuous (fun g : G => (unramifiedDegree K Ω g).toAdd) from continuous_unramifiedDegree), by
      intro g h
      dsimp only
      rw [map_mul];exact map_add pr _ _⟩
  have degree (a : Kˣ) (z : G) (hz : (z : A) = recip a) :
      d.val z = (ord (a : K) : ZMod p) := by
    change proj P (unramifiedDegree K Ω z).toAdd = _
    rw [unramifiedDegree_of_mk_eq_localReciprocityLimit hz]
    exact map_intCast (proj P) _
  have dw : d.val w = 1 := by rw [degree b w hw];simp [b,ord_uniformizer hπ]
  have dt : d.val t = 0 := by rw [degree _ t ht,coe_unitsIncl,ord_unit,Int.cast_zero]
  refine ⟨t,fun x hx g hg => ?_⟩
  let y := x - x.val w • d
  obtain ⟨f,cf,hf⟩ := abelianLift y
  have zero (z : G) (hz : x.val z = x.val w * d.val z) : f z = 1 := by
    rw [hf]
    exact show x.val z - x.val w * d.val z = 0 from sub_eq_zero.mpr hz
  have kill := hu (f.comp recip) (by
    rw [MonoidHom.comp_apply,← ht]
    exact zero t (by rw [hx,dt,mul_zero]))
  have full : ∀ a : Kˣ, f (recip a) = 1 := by
    intro a
    obtain ⟨⟨i,v⟩,rfl⟩ := (unitsEquivIntProd hπ).symm.surjective a
    change f (recip (b ^ i.toAdd * unitsIncl K v)) = 1
    rw [map_mul,map_zpow,map_mul,map_zpow,← hw,zero w (by rw [dw,mul_one]),one_zpow,one_mul]
    exact kill v
  have all : ∀ z : A, f z = 1 := by
    intro z
    exact closure_minimal (s:=Set.range recip) (t:={z | f z=1})
      (by rintro _ ⟨a,rfl⟩;exact full a) (isClosed_eq cf continuous_const)
      ((show DenseRange recip from denseRange_localReciprocityLimit) z)
  have eq := (hf g).symm.trans (all g)
  change x.val g - x.val w * d.val g = 0 at eq
  have gd : unramifiedDegree K Ω g = 1 := by
    rw [← MonoidHom.mem_ker,ker_unramifiedDegree];exact hg
  have dz : d.val g = 0 := by
    change proj P (unramifiedDegree K Ω g).toAdd = _
    rw [gd];exact map_zero (proj P)
  exact (sub_eq_zero.mp eq).trans (by rw [dz,mul_zero])
end PhaseSeventeen
end
open NumberField TauCeti.RestrictedRamification PhaseSeventeen GroundTheory.Global
namespace MasseyResearch
theorem dimensionFromOneEvaluation {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    (inf : V →ₗ[k] W) (e : W →ₗ[k] k) (descent : e.ker ≤ inf.range) :
    Module.finrank k W ≤ Module.finrank k V + 1 := by
  have h := e.finrank_range_add_finrank_ker
  have g := (Submodule.finrank_mono descent).trans inf.finrank_range_le
  have b := Submodule.finrank_le (LinearMap.range e)
  rw [Module.finrank_self] at b;omega

variable {p : ℕ} [Fact p.Prime]
theorem finiteGlobalCharacters (K : FiniteSubfield) (p : ℕ) [Fact p.Prime] (B : Finset (Places K.1)) :
    Finite (globalChars p K.1 B) := by
  classical
  haveI : Finite (globalChars p K.1 (B ∪ primesOverP K.1 p : Finset _)) :=
    PhaseSixteen.finiteAt _ Finset.subset_union_right
  exact Finite.of_injective _ (charInflateInjective (p:=p) (K:=K.1)
    (show (B : Set _) ⊆ (↑(B ∪ primesOverP K.1 p) : Set _) from Finset.subset_union_left))

theorem arithmeticTameGrowth {K : FiniteSubfield} [DecidableEq (Places K.1)] (B : Finset (Places K.1)) (q : Places K.1)
    (away : (p : 𝓞 K.1) ∉ q.asIdeal) (τ : SeparableClosure K.1 →ₐ[K.1] SeparableClosure (q.adicCompletion K.1)) :
    dimChars p K.1 (insert q B) ≤ dimChars p K.1 B+1 := by
  classical
  let U := insert q B
  let h : (B : Set (Places K.1)) ⊆ (U : Set (Places K.1)) := Finset.subset_insert q B
  haveI := finiteGlobalCharacters K p B
  haveI := finiteGlobalCharacters K p U
  haveI : FiniteDimensional (ZMod p) (globalChars p K.1 B) := Module.Finite.of_finite
  haveI : FiniteDimensional (ZMod p) (globalChars p K.1 U) := Module.Finite.of_finite
  have hp : (p : 𝓀[q.adicCompletion K.1]) ≠ 0 := by
    intro hz
    apply away
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (residueEquivInteger q).injective
    rw [map_zero,map_natCast,map_natCast];exact hz
  obtain ⟨t,ht⟩ := tameLocal hp
  let φ := localToGaloisGroupS K.1 (↑U) q τ
  apply dimensionFromOneEvaluation (pullChar (p:=p) (transition K.1 h)) (evalChar (φ t))
  intro x hx
  have z := ht (pullChar φ x) hx
  apply characterDescent h x
  intro v hv hn σ g hg
  rcases Finset.mem_insert.mp hv with eq|hv
  · subst v
    exact (scalarLocEmbeddingIndependent (K:=K.1) (p:=p) (↑U) q τ σ x g).trans (z g hg)
  · exact False.elim (hn hv)
end MasseyResearch
#check @PhaseSeventeen.unitTest
#print axioms PhaseSeventeen.unitTest
#check @PhaseSeventeen.abelianLift
#print axioms PhaseSeventeen.abelianLift
#check @PhaseSeventeen.tameLocal
#print axioms PhaseSeventeen.tameLocal
#check @MasseyResearch.dimensionFromOneEvaluation
#print axioms MasseyResearch.dimensionFromOneEvaluation
#check @MasseyResearch.finiteGlobalCharacters
#print axioms MasseyResearch.finiteGlobalCharacters
#check @MasseyResearch.arithmeticTameGrowth
#print axioms MasseyResearch.arithmeticTameGrowth
