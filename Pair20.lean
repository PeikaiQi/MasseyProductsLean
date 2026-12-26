import Witness20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch PhaseSeventeen
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem underFinite {L : Type} [Field L] [NumberField L] [Algebra K L] (v : Places K) :
    {w : Places L | GroundTheory.ProfCoh.underPlace (F:=K) w = v}.Finite := by
  obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let b := algebraMap (𝓞 K) (𝓞 L) a
  have nz : b ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))).mpr ne
  have fin := Ideal.finite_factors (I:=Ideal.span {b}) (by
    rw [ne_eq,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot];exact nz)
  refine fin.subset ?_
  rintro w (rfl : GroundTheory.ProfCoh.underPlace (F:=K) w=v)
  change w.asIdeal ∣ Ideal.span {b}
  exact Ideal.dvd_span_singleton.mpr ha

theorem absolutePair (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (a b : scalarChars p (AbsoluteGaloisGroup K)) (x : AbsoluteGaloisGroup K) :
    {v : Places K | ∃ u, a.val (absoluteGaloisGroupMap (τ v) u)=a.val x ∧
      b.val (absoluteGaloisGroupMap (τ v) u)=b.val x}.Infinite := by
  classical
  obtain ⟨B,_,f,cf,h⟩ := descendPrimitive ∅ (fun g => (a.val g,b.val g)) (a.property.1.prodMk b.property.1)
  have sur : Function.Surjective (stageProj B) := (restrictionQuotient K _).surjective
  have factor (l : ZMod p × ZMod p → ZMod p) (z : scalarChars p (AbsoluteGaloisGroup K))
      (hl : ∀ g,l (a.val g,b.val g)=z.val g) :
      ∃ y : globalChars p K B,∀ g,y.val (stageProj B g)=z.val g := by
    have back (g) : (l ∘ f) (stageProj B g)=z.val g := by rw [Function.comp_apply,h,hl]
    refine ⟨⟨l ∘ f,(continuous_of_discreteTopology (f:=l)).comp cf,?_⟩,back⟩
    intro g k
    obtain ⟨g,rfl⟩ := sur g
    obtain ⟨k,rfl⟩ := sur k
    rw [← map_mul,back,back,back,z.property.2]
  obtain ⟨y,hy⟩ := factor Prod.fst a (fun _ => rfl)
  obtain ⟨z,hz⟩ := factor Prod.snd b (fun _ => rfl)
  apply (simultaneousFrob τ B y z (stageProj B x)).mono
  rintro v ⟨_,u,t⟩
  let r := frob (v.adicCompletion K)
  exact ⟨r,(hy _).symm.trans (u.trans (hy x)),(hz _).symm.trans (t.trans (hz x))⟩
end
end PhaseTwenty
#check @PhaseTwenty.underFinite
#print axioms PhaseTwenty.underFinite
#check @PhaseTwenty.absolutePair
#print axioms PhaseTwenty.absolutePair
