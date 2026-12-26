import Sparse17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.Global GroundTheory.Global.IdeleGroup NumberField IsDedekindDomain IntermediateField TauCeti MasseyResearch
namespace PhaseSeventeen
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
abbrev fieldStage (K : Type) [Field K] := FiniteGaloisIntermediateField K (SeparableClosure K)
def maximalPExtension (K : Type) [Field K] (p : ℕ) := ⨆ F : {F : fieldStage K // IsPGroup p (F ≃ₐ[K] F)}, F.val.toIntermediateField

theorem normCover (L : fieldStage K) (dis : L.toIntermediateField ⊓ maximalPExtension K p = ⊥)
    (N : Subgroup (IdeleClassGroup K)) (incl : (ideleClassNorm K L).range ≤ N)
    (power : ∀ x : IdeleClassGroup K,x^p ∈ N) : N=⊤ := by
  let E := maxAbelian K L
  have incl' : (ideleClassNorm K E).range ≤ N := by
    unfold E
    rw [range_ideleClassNorm_maxAbelian]
    exact incl
  let A := fixedField (N.map (reciprocityMap K E))
  have normA : (ideleClassNorm K A).range = N := range_ideleClassNorm_fixedField N incl'
  have P : IsPGroup p Gal(A/K) := by
    intro σ
    obtain ⟨x,rfl⟩ := reciprocityMap_surjective σ
    refine ⟨1,?_⟩
    rw [pow_one,← map_pow,← MonoidHom.mem_ker,ker_reciprocityMap,normA]
    exact power x
  let f : A →ₐ[K] SeparableClosure K :=
    L.toIntermediateField.val.comp (E.val.comp A.val)
  let τ := f.equivFieldRange
  letI : FiniteDimensional K f.fieldRange := τ.toLinearEquiv.finiteDimensional
  letI : IsGalois K f.fieldRange := IsGalois.of_algEquiv τ
  have pf : IsPGroup p Gal(f.fieldRange/K) := by
    rw [IsPGroup.iff_card,IsGalois.card_aut_eq_finrank,← τ.toLinearEquiv.finrank_eq,← IsGalois.card_aut_eq_finrank]
    exact IsPGroup.iff_card.mp P
  have leL : f.fieldRange ≤ L.toIntermediateField := by
    rintro _ ⟨x,rfl⟩
    exact ((x.val).val).property
  have leP : f.fieldRange ≤ maximalPExtension K p :=
    le_iSup (fun F : {F : fieldStage K // IsPGroup p (F ≃ₐ[K] F)} => F.val.toIntermediateField) ⟨⟨f.fieldRange⟩,pf⟩
  have eq : f.fieldRange = ⊥ := bot_unique ((le_inf leL leP).trans dis.le)
  have one : Module.finrank K A = 1 := by
    rw [τ.toLinearEquiv.finrank_eq,eq,IntermediateField.finrank_bot]
  rw [← Subgroup.index_eq_one,← normA,index_range_ideleClassNorm_eq_finrank_of_isMulCommutative,one]

local notation "M" => Multiplicative (ZMod p)
theorem normPair (L : fieldStage K) (dis : L.toIntermediateField ⊓ maximalPExtension K p = ⊥)
    (q : IdeleClassGroup K →* (M × M)) (z : IdeleGroup K) :
    ∃ u : IdeleGroup L,q (IdeleClassGroup.mk K (ideleNorm K L u)) = q (IdeleClassGroup.mk K z) := by
  let N := q.ker ⊔ (ideleClassNorm K L).range
  have h := normCover L dis N le_sup_right (by
    intro x
    apply (show q.ker ≤ N from le_sup_left)
    rw [MonoidHom.mem_ker,map_pow]
    have e (a : M) : a^p=1 := by
      change p • a.toAdd = (0:ZMod p)
      rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    exact Prod.ext (e _) (e _))
  have mem : IdeleClassGroup.mk K z ∈ N := by rw [h];trivial
  unfold N at mem
  obtain ⟨x,hx,_,⟨y,rfl⟩,eq⟩ := (Subgroup.mem_sup_of_normal_right (s:=q.ker) (t:=(ideleClassNorm K L).range)).mp mem
  obtain ⟨u,rfl⟩ := IdeleClassGroup.mk_surjective L y
  refine ⟨u,?_⟩
  rw [← ideleClassNorm_mk,← eq,map_mul,MonoidHom.mem_ker.mp hx,one_mul]
end
end PhaseSeventeen
#check @PhaseSeventeen.maximalPExtension
#print axioms PhaseSeventeen.maximalPExtension
#check @PhaseSeventeen.normCover
#print axioms PhaseSeventeen.normCover
#check @PhaseSeventeen.normPair
#print axioms PhaseSeventeen.normPair
