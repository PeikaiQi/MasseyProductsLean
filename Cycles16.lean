import Scalar15
open GroundTheory.ProfCoh CategoryTheory PhaseThirteen PhaseFourteen MasseyResearch TauCeti TauCeti.ContCohomology
namespace PhaseSixteen
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 95000
set_option quotPrecheck false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
local instance scalarAct (H : Type) [Group H] : DistribMulAction H (ZMod p) :=
  DistribMulAction.compHom (ZMod p) (1 : H →* AddMonoid.End (ZMod p))
local instance scalarCont (H : Type) [Group H] [TopologicalSpace H] : ContinuousSMul H (ZMod p) := ⟨continuous_snd⟩

variable (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]
    (c : A ≃+ ZMod p) (triv : ∀ (g : G) (x : A), A.ρ g x = x)

include triv in
theorem liftTwo (z : Z2 G (ZMod p)) :
    ∃ w : cocycles A 2, ∀ g h, c (cochainOf A (cocycleι A 2 w) ![g,h]) = z.val (g,h) := by
  let w := mkCochain A (fun v : Fin 2 → G => c.symm (z.val (v 0,v 1)))
    (((IsLocallyConstant.iff_continuous _).mpr ((mem_C2_iff.mp z.property.1).comp
      ((continuous_apply 0).prodMk (continuous_apply 1)))).comp c.symm)
  have hz : ((cochainsComplex A).d 2 3).hom w = 0 := by
    apply cochainOf_injective (A:=A)
    funext v
    have hv : v = ![v 0,v 1,v 2] := by funext i; fin_cases i <;> rfl
    rw [hv,OrderTwo.cochainOf_d_two,triv]
    have h := congrFun (show d2 G (ZMod p) z.val = 0 from z.property.2) (v 0,v 1,v 2)
    apply c.injective
    rw [map_sub,map_add,map_sub]
    change _ = c 0
    rw [map_zero]
    exact (show (c (c.symm (z.val (v 1,v 2)))) - c (c.symm (z.val (v 0*v 1,v 2))) +
      c (c.symm (z.val (v 0,v 1*v 2))) - c (c.symm (z.val (v 0,v 1))) = 0 from by
        simp only [AddEquiv.apply_symm_apply]; exact h)
  refine ⟨(cochainsComplex A).cyclesMk w 3 (by simp) hz,fun g h => ?_⟩
  exact (congrArg (fun a => c (cochainOf A a ![g,h])) ((cochainsComplex A).i_cyclesMk _ _ _ hz)).trans
    (c.apply_symm_apply _)

include triv in
theorem primitive (w : cocycles A 2) (zero : historicalPi A 2 w = 0) :
    ∃ b : G → ZMod p, Continuous b ∧ ∀ g h,
      c (cochainOf A (cocycleι A 2 w) ![g,h]) = b h - b (g*h) + b g := by
  change ((cochainsComplex A).homologyπ 2).hom w = 0 at zero
  rw [homologyπ_eq_zero_iff,CochainComplex.prev_nat_succ] at zero
  obtain ⟨u,hu⟩ := zero
  have t : Continuous (fun g : G => (![g] : Fin 1 → G)) :=
    continuous_pi fun i => by fin_cases i; exact continuous_id
  refine ⟨fun g => c (cochainOf A u ![g]), ((isLocallyConstant_cochainOf (A:=A) u).comp c).continuous.comp t, ?_⟩
  intro g h
  have he := congrArg (fun a => cochainOf A a ![g,h]) hu
  rw [OrderTwo.cochainOf_d_one,triv] at he
  exact (congrArg c he.symm).trans (by rw [map_add,map_sub])

end
end PhaseSixteen
#check @PhaseSixteen.liftTwo
#print axioms PhaseSixteen.liftTwo
#check @PhaseSixteen.primitive
#print axioms PhaseSixteen.primitive
