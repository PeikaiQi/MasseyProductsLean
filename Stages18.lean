import Actual18
import Orth18
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
open TauCeti.RestrictedRamification PhaseSixteen PhaseSeventeen

variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)] (e : placeEmbeddings K.1)
theorem allStages (roots : hasRoots K.1 p) : reducedStages (p:=p) e := by
  rcases Nat.even_or_odd p with even|odd
  · constructor
    · intro B A cov dis
      exact splitBoth e B A dis (selectedBoth e (B∪A)
        (fun v hv => Finset.mem_union_left _ (cov ((mem_primesOverP K.1 p v).mpr hv))) even roots)
    · intro W cov n hn χ D
      exact evenPrefix e W even (fun v hv => cov ((mem_primesOverP K.1 p v).mpr hv)) roots hn D
  · exact ordinaryStages e (Or.inl odd) roots

theorem allInputs (roots : hasRoots K.1 p) : stageGlobalInputs (p:=p) e :=
  recoverScalarStages e (allStages e roots)
theorem classicalAt (roots : hasRoots K.1 p) : classicalPartTwo (p:=p) e :=
  ⟨allCup,allInputs e roots⟩

end
end PhaseEighteen

#check @PhaseEighteen.allStages
#print axioms PhaseEighteen.allStages
#check @PhaseEighteen.allInputs
#print axioms PhaseEighteen.allInputs
#check @PhaseEighteen.classicalAt
#print axioms PhaseEighteen.classicalAt
