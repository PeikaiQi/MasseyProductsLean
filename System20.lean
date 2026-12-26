import Approx20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch PhaseSeventeen
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable {n : ℕ} [NeZero n]
    {χ : Fin n → AbsoluteGaloisGroup K → ZMod p} (hn : 3≤n) (D : DefiningSystem (AbsoluteGaloisGroup K) (ZMod p) n χ)
include hn in
theorem absoluteSystemStage (P : Finset (Places K)) :
    ∃ B : Finset (Places K),P⊆B ∧ ∃ (xs : Fin n → globalChars p K B)
      (E : DefiningSystem (GalS K B) (ZMod p) n (fun i => (xs i).val)),
      ∀ i j g,E.entry i j (stageProj B g)=D.entry i j g := by
  let u (g : AbsoluteGaloisGroup K) := fun i j => D.entry i j g
  have c : Continuous u := continuous_pi fun i => continuous_pi fun j => D.continuous_entry i j
  obtain ⟨B,hB,t,ct,ht⟩ := descendPrimitive P u c
  let q := stageProj B
  have sur : Function.Surjective q := (restrictionQuotient K _).surjective
  let f i j := fun g => t g i j
  have back i j g : f i j (q g)=D.entry i j g := congrFun (congrFun (ht g) i) j
  let x (i : Fin n) := f i.castSucc i.succ
  have system : ∃ E : DefiningSystem (GalS K B) (ZMod p) n x,E.entry=f := by
    refine ⟨⟨f,?_,fun _ => rfl,?_,?_⟩,rfl⟩
    · intro i j
      exact (continuous_apply j).comp ((continuous_apply i).comp ct)
    · intro i j hij hc g k
      obtain ⟨a,rfl⟩ := sur g
      obtain ⟨b,rfl⟩ := sur k
      simp only [← map_mul,back,D.entry_mul i j hij hc]
    · intro i j bad;funext b
      obtain ⟨a,rfl⟩ := sur b
      rw [back,D.entry_eq_zero i j bad];rfl
  obtain ⟨E,hE⟩ := system
  refine ⟨B,hB,fun i => ⟨x i,E.continuous_adjacent i,E.adjacent_mul (by omega) i⟩,E,?_⟩
  rw [hE];exact back
end
end PhaseTwenty
#check @PhaseTwenty.absoluteSystemStage
#print axioms PhaseTwenty.absoluteSystemStage
