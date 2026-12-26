import Arch18
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
attribute [local instance 2000] Rep.hV2

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {S : Type} {H : S → Type} [∀ i,Group (H i)] [∀ i,TopologicalSpace (H i)] [∀ i,IsTopologicalGroup (H i)] [Fintype S]
  {R : Type} {L : R → Type} [∀ i,Group (L i)] [∀ i,TopologicalSpace (L i)] [∀ i,IsTopologicalGroup (L i)] [Fintype R]
  (φ : ∀ i,H i →ₜ* G) (ψ : ∀ i,L i →ₜ* G)
  (M B : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep M] [IsDiscreteRep B]
  (u : M ≃+ ZMod p) (huv : ∀ g (x : M), M.ρ g x=x)
  (v : B ≃+ ZMod p) (hv : ∀ g (x : B), B.ρ g x=x)
  (P : ∀ j, cohomology (Rep.res (φ j).toMonoidHom M) 1 →+ cohomology (Rep.res (φ j).toMonoidHom B) 1 →+ QZ)
  (Q : ∀ j, cohomology (Rep.res (ψ j).toMonoidHom M) 1 →+ cohomology (Rep.res (ψ j).toMonoidHom B) 1 →+ QZ)
  (hp : ∀ j, Function.Bijective (P j)) (hq : ∀ j,Function.Bijective (Q j))
theorem sumsZero {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [Fintype J]
    (a : I → ZMod p) (b : J → ZMod p) (c : I → QZ) (d : J → QZ)
    (zero : (∑ i,a i)+(∑ j,b j)=0) (h : ∀ i,zmodToQZ p (a i) = c i)
    (k : ∀ j,zmodToQZ p (b j) = d j) :
    (∑ i,c i)+(∑ j,d j)=0 := by
  simp_rw [← h,← k]
  rw [← map_sum,← map_sum,← map_add,zero,map_zero]

include hp hq u v huv hv in
theorem charOrth (image : ∀ X : ptTLocal φ ψ M 1,
    (∀ y : cohomology B 1, (∑ j,P j (X.1 j) (ptRes φ B j 1 y)) + (∑ j,Q j (X.2 j) (ptRes ψ B j 1 y)) = 0) →
      ∃ z : cohomology M 1,(ptTGlobalToLocal φ ψ M 1).hom z=X) :
    ∃ (P : (v : S) → fibreChars p ((φ) v) ≃ₗ[ZMod p] Module.Dual (ZMod p) (fibreChars p ((φ) v)))
      (Q : (v : R) → fibreChars p ((ψ) v) ≃ₗ[ZMod p] Module.Dual (ZMod p) (fibreChars p ((ψ) v))),
      ∀ (x : ∀ v, fibreChars p ((φ) v)) (w : ∀ v, fibreChars p ((ψ) v)),
        (∀ y : scalarChars p G, (∑ v, P v (x v) (pullChar ((φ) v) y)) +
          (∑ v, Q v (w v) (pullChar ((ψ) v) y)) = 0) →
          ∃ z : scalarChars p G, (∀ v, pullChar ((φ) v) z = x v) ∧ (∀ v, pullChar ((ψ) v) z = w v) := by
  let a0 (j : S) := (charComparison (Rep.res ((φ) j).toMonoidHom M) u (fun g => huv ((φ) j g))).choose
  let b0 (j : S) := (charComparison (Rep.res ((φ) j).toMonoidHom B) v (fun g => hv ((φ) j g))).choose
  have res0 (j : S) := localLinear (p:=p) (a0 j) (b0 j)
    (P j) (hp j)
  have sq0 (j : S) (y : cohomology B 1) :
      (b0 j).symm (pullChar ((φ) j) ((charComparison B v hv).choose y)) = ptRes φ B j 1 y :=
    (AddEquiv.symm_apply_eq _).mpr (characterSquare B v hv ((φ) j) y).symm
  let a1 (j : R) := (charComparison (Rep.res ((ψ) j).toMonoidHom M) u (fun g => huv ((ψ) j g))).choose
  let b1 (j : R) := (charComparison (Rep.res ((ψ) j).toMonoidHom B) v (fun g => hv ((ψ) j g))).choose
  have res1 (j : R) := localLinear (p:=p) (a1 j) (b1 j)
    (Q j) (hq j)
  have sq1 (j : R) (y : cohomology B 1) :
      (b1 j).symm (pullChar ((ψ) j) ((charComparison B v hv).choose y)) = ptRes ψ B j 1 y :=
    (AddEquiv.symm_apply_eq _).mpr (characterSquare B v hv ((ψ) j) y).symm
  refine ⟨fun j => (res0 j).choose,fun j => (res1 j).choose,?_⟩
  intro x w ann
  let X : ptTLocal φ ψ M 1 := (fun j => (a0 j).symm (x j),fun j => (a1 j).symm (w j))
  have lifted : ∃ z : cohomology M 1,(ptTGlobalToLocal φ ψ M 1).hom z = X := by
    apply image X
    intro y
    let z := (charComparison B v hv).choose y
    refine sumsZero (fun j => (res0 j).choose (x j) (pullChar ((φ) j) z))
      (fun j => (res1 j).choose (w j) (pullChar ((ψ) j) z)) _ _ (ann z) ?_ ?_
    · intro j
      exact ((res0 j).choose_spec _ _).trans
        (congrArg (P j ((a0 j).symm (x j))) (sq0 j y))
    · intro j
      exact ((res1 j).choose_spec _ _).trans
        (congrArg (Q j ((a1 j).symm (w j))) (sq1 j y))
  obtain ⟨z,hz⟩ := lifted
  rw [ptTGlobalToLocal_apply] at hz
  refine ⟨(charComparison M u huv).choose z,?_,?_⟩
  · intro j
    refine (characterSquare M u huv ((φ) j) z).symm.trans ?_
    exact (congrArg (a0 j) (congrFun (congrArg Prod.fst hz) j)).trans ((a0 j).apply_symm_apply _)
  · intro j
    refine (characterSquare M u huv ((ψ) j) z).symm.trans ?_
    exact (congrArg (a1 j) (congrFun (congrArg Prod.snd hz) j)).trans ((a1 j).apply_symm_apply _)
end
end
end PhaseEighteen
#check @PhaseEighteen.sumsZero
#print axioms PhaseEighteen.sumsZero
#check @PhaseEighteen.charOrth
#print axioms PhaseEighteen.charOrth
