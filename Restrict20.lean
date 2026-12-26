import Scalar20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch PhaseSeventeen
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (AbsoluteGaloisGroup K) A] [ContinuousSMul (AbsoluteGaloisGroup K) A]

theorem vanishOver (p : ℕ) [Fact p.Prime] [Module (ZMod p) A]
    (e : placeEmbeddings K) (f : Z1 (AbsoluteGaloisGroup K) A)
    (loc : ∀ j, locallyPrincipal f.val (absoluteLoc K e j))
    {L : Type} [Field L] [NumberField L] [Algebra K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (triv : ∀ g (a : A),absoluteGaloisGroupMap τ g • a=a)
    (g : AbsoluteGaloisGroup L) : f.val (absoluteGaloisGroupMap τ g)=0 := by
  classical
  let q := absoluteGaloisGroupMap τ
  let j (w : Places L) : SeparableClosure L →ₐ[L] SeparableClosure (w.adicCompletion L) := IsSepClosed.lift
  have zero (w : Places L) (u : AbsoluteGaloisGroup (w.adicCompletion L)) :
      f.val (q (absoluteGaloisGroupMap (j w) u))=0 := by
    let v := GroundTheory.ProfCoh.underPlace (F:=K) w
    obtain ⟨r,hr⟩ := towerLocal τ w v (e (.inl v)) (j w)
    obtain ⟨h,hh⟩ := hr u
    let x := absoluteLoc K e (.inl v) h
    change q (absoluteGaloisGroupMap (j w) u)=r⁻¹*x*r at hh
    have tx (a : A) : x • a = a := by
      have t := triv (absoluteGaloisGroupMap (j w) u) (r⁻¹ • a)
      rw [hh,mul_smul,smul_inv_smul,mul_smul] at t
      exact (MulAction.injective r⁻¹) t
    obtain ⟨a,ha⟩ := loc (.inl v)
    rw [hh]
    exact conjugateZero20 f r x ((ha h).trans (by change x • a-a=0;rw [tx,sub_self])) tx
  let B := Module.Free.chooseBasis (ZMod p) A
  apply B.repr.injective
  rw [map_zero]
  ext i
  let l := B.coord i
  obtain ⟨cf,hf⟩ := mem_Z1_iff.mp f.property
  let b : scalarChars p (AbsoluteGaloisGroup L) := ⟨fun u => l (f.val (q u)),
    (continuous_of_discreteTopology (f:=l)).comp (cf.comp q.continuous),by
      intro x y
      dsimp only
      rw [map_mul,hf,triv,map_add,add_comm]⟩
  exact scalarHasse j b (fun w u => by change l (f.val (q _))=0;rw [zero,map_zero]) g
end
end PhaseTwenty
#check @PhaseTwenty.vanishOver
#print axioms PhaseTwenty.vanishOver
