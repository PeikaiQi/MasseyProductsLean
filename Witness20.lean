import Eventual20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch PhaseSeventeen
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section

variable {G Q A : Type} [Group G] [TopologicalSpace G] [Group Q] [Fintype Q]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]
theorem primeToPRestriction (q : G →* Q) (sur : Function.Surjective q)
    (degree : (Fintype.card Q : ZMod p)≠0) (f : Z1 G A)
    (kill : ∀ g∈q.ker,f.val g=0) :
    ∃ a : A,∀ g,f.val g=g • a-a := by
  classical
  let lift := Function.surjInv sur
  have sect (x) : q (lift x)=x := Function.rightInverse_surjInv sur x
  have coc := (mem_Z1_iff.mp f.property).2
  have same {g h : G} (eq : q g=q h) : f.val g=f.val h := by
    have hz := kill (g⁻¹*h) (by change q (g⁻¹*h)=1;rw [map_mul,map_inv,eq,inv_mul_cancel])
    have id := coc g (g⁻¹*h);rw [mul_inv_cancel_left,hz,smul_zero,zero_add] at id;exact id.symm
  let S := ∑ x : Q,f.val (lift x)
  let d : ZMod p := Fintype.card Q
  refine ⟨(-d⁻¹) • S,fun g => ?_⟩
  have eq : S = g • S + d • f.val g := calc
    S = ∑ x : Q, f.val (lift (q g*x)) := (Equiv.sum_comp (Equiv.mulLeft (q g)) (fun x => f.val (lift x))).symm
    _ = ∑ x : Q, (g • f.val (lift x)+f.val g) := Finset.sum_congr rfl (fun x _ => (same (show q (lift (q g*x))=q (g*lift x) by rw [sect,map_mul,sect])).trans (coc _ _))
    _ = _ := by simp [S,d,Finset.sum_add_distrib,Finset.smul_sum,Nat.cast_smul_eq_nsmul]
  have law (c : ZMod p) (x : A) : g • (c • x)=c • (g • x) := by
    let m : A →+ A := ⟨⟨fun y => g • y,smul_zero g⟩,smul_add g⟩
    exact ZMod.map_smul m c x
  rw [law,← smul_sub,show g • S-S= -(d • f.val g) from (congrArg (fun w => g • S-w) eq).trans (by abel)]
  rw [smul_neg,neg_smul,neg_neg,smul_smul,inv_mul_cancel₀ degree,one_smul]
end
noncomputable section
variable {G Q A : Type} [Group G] [TopologicalSpace G] [Group Q] [Fintype Q]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [Finite A] [DistribMulAction G A] [ContinuousSMul G A]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]
theorem mixedKernelWitness (q : G →* Q) (sur : Function.Surjective q) (deg : (Fintype.card Q : ZMod p)≠0)
    (act : ∀ g∈q.ker,∀ x : A,g • x=x) (a : scalarChars p G) (ha : a≠0) (f : Z1 G A) (hf : H1pi _ _ f≠0) :
    ∃ g∈q.ker,a.val g≠0 ∧ f.val g≠0 := by
  obtain ⟨u,hu⟩ := PhaseSeventeen.nonzeroAt a ha
  let x := u^Fintype.card Q
  have xk : x∈q.ker := by change q (u^_)=1;rw [map_pow,pow_card_eq_one]
  have ax : a.val x≠0 := by
    have eq := congrArg Multiplicative.toAdd ((charHom a).map_pow u (Fintype.card Q))
    change a.val x=Fintype.card Q • a.val u at eq
    rw [eq,nsmul_eq_mul];exact mul_ne_zero deg hu
  obtain ⟨y,yk,fy⟩ : ∃ y∈q.ker,f.val y≠0 := by
    by_contra! all
    obtain ⟨z,hz⟩ := primeToPRestriction q sur deg f all
    exact hf (H1pi_eq_zero_iff.mpr (mem_B1_iff.mpr ⟨z,fun g => (hz g).symm⟩))
  by_cases fx : f.val x=0
  · by_cases ay : a.val y=0
    · exact ⟨x*y,q.ker.mul_mem xk yk,by rwa [a.property.2,ay,add_zero],by rwa [(mem_Z1_iff.mp f.property).2,act x xk,fx,add_zero]⟩
    · exact ⟨y,yk,ay,fy⟩
  · exact ⟨x,xk,ax,fx⟩
end
end PhaseTwenty
#check @PhaseTwenty.primeToPRestriction
#print axioms PhaseTwenty.primeToPRestriction
#check @PhaseTwenty.mixedKernelWitness
#print axioms PhaseTwenty.mixedKernelWitness
