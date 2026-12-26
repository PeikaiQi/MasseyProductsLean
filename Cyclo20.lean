import Central20
set_option linter.all false
set_option maxHeartbeats 1300000
open TauCeti TauCeti.RestrictedRamification IntermediateField NumberField
namespace MasseyResearch
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
theorem equalRootsAtPrime {A : Type} [CommRing A] [IsDomain A] (Q : Ideal A) [Q.IsPrime] {x y : A}
    (hx : x^p=1) (hy : y^p=1) (primeUnit : (p:A)∉Q) (same : x-y∈Q) : x=y := by
  by_contra ne
  have zs := geom_sum₂_mul x y p
  rw [hx,hy,sub_self] at zs
  have eq := (mul_eq_zero.mp zs).resolve_right (sub_ne_zero.mpr ne)
  let f := Ideal.Quotient.mk Q
  have red : f x=f y := Ideal.Quotient.eq.mpr same
  have nz : f y≠0 := by intro h;have hy' := congrArg f hy;rw [map_pow,h,zero_pow (Fact.out : p.Prime).ne_zero,map_one] at hy';exact zero_ne_one hy'
  have mapzero := congrArg f eq
  rw [map_sum,map_zero] at mapzero
  have terms (i : ℕ) (hi : i∈Finset.range p) : f (x^i*y^(p-1-i))=(f y)^(p-1) := by
    rw [map_mul,map_pow,map_pow,red,← pow_add];congr 1;have := Finset.mem_range.mp hi;omega
  rw [Finset.sum_congr rfl terms,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at mapzero
  apply primeUnit
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  rw [map_natCast];exact (mul_eq_zero.mp mapzero).resolve_right (pow_ne_zero _ nz)
theorem cyclotomicAtPrime (F : fieldStage K) {ζ : F} (prim : IsPrimitiveRoot ζ p) (gen : adjoin K {ζ}=⊤) (v : Places K) (away : (p : 𝓞 K)∉v.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 F) v.asIdeal := by
  letI : NumberField F := NumberField.of_module_finite K F
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro Q hQ lies
  letI := lies
  have awayQ : (p : 𝓞 F)∉Q := by
    intro h;apply away;rw [lies.over];change algebraMap (𝓞 K) (𝓞 F) (p : 𝓞 K)∈Q;simpa using h
  have one (σ : Q.inertia (F ≃ₐ[K] F)) : σ.val=1 := by
    let z := prim.toInteger
    have eq : σ.val • z=z := equalRootsAtPrime Q (by rw [← smul_pow',prim.toInteger_isPrimitiveRoot.pow_eq_one,smul_one]) prim.toInteger_isPrimitiveRoot.pow_eq_one awayQ (σ.property z)
    have agree : σ.val ζ=(1 : F ≃ₐ[K] F) ζ := congrArg (fun a : 𝓞 F => a.val) eq
    apply AlgEquiv.ext;intro a
    have mem : a∈adjoin K {ζ} := gen ▸ trivial
    induction mem using IntermediateField.adjoin_induction with
    | mem z hz => simpa using (Set.mem_singleton_iff.mp hz ▸ agree)
    | algebraMap z => rw [AlgEquiv.commutes,AlgEquiv.commutes]
    | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
    | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
    | inv a _ ha => rw [map_inv₀,map_inv₀,ha]
  haveI : Subsingleton (Q.inertia (F ≃ₐ[K] F)) := ⟨fun a b => Subtype.ext ((one a).trans (one b).symm)⟩
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q (F ≃ₐ[K] F),← Ideal.card_inertia_eq_ramificationIdxIn (G:=F ≃ₐ[K] F) v.asIdeal Q]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
def unramifiedRoots := ∀ B : Finset (Places K), primesOverP K p⊆B →
  ∃ (F : FiniteGaloisIntermediateField K (unramifiedStage B)) (ζ : F),IsPrimitiveRoot ζ p
theorem verifiedUnramifiedRoots : unramifiedRoots (K:=K) (p:=p) := by
  intro B contains
  obtain ⟨F,ζ,prim,gen⟩ := chooseCyclotomicField (K:=K) (p:=p)
  have sub : F.toIntermediateField ≤ unramifiedStage B := by
    intro x hx
    exact (GroundTheory.ProfCoh.mem_maxUnramifiedOutside_iff (↑B : Set (Places K))).mpr
      ⟨F.toIntermediateField,inferInstance,fun v hv => cyclotomicAtPrime F prim gen v
        (fun h => hv (contains ((mem_primesOverP K p v).mpr h))),hx⟩
  let z := inclusion sub ζ
  have hz : IsPrimitiveRoot z p := prim.map_of_injective (inclusion sub).injective
  let L := adjoin K {z}
  haveI : IsCyclotomicExtension {p} K L := (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin p K _ L hz).mpr rfl
  haveI : IsGalois K L := IsCyclotomicExtension.isGalois {p} K L
  haveI : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {p} K L
  let w : L := ⟨z,subset_adjoin K _ (Set.mem_singleton _)⟩
  exact ⟨⟨L⟩,w,(IsPrimitiveRoot.map_iff_of_injective L.val.injective).mp hz⟩
end
end MasseyResearch


#check @MasseyResearch.equalRootsAtPrime
#print axioms MasseyResearch.equalRootsAtPrime
#check @MasseyResearch.cyclotomicAtPrime
#print axioms MasseyResearch.cyclotomicAtPrime
#check @MasseyResearch.verifiedUnramifiedRoots
#print axioms MasseyResearch.verifiedUnramifiedRoots
