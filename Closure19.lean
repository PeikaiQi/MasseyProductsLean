import Transport19
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 350000
variable (K : FiniteSubfield) (U : Set (Places K.1))
abbrev closureIso := IsAlgClosure.equiv K.1 (SeparableClosure K.1) (AlgebraicClosure ℚ)
abbrev groupIso := autChange (stageIso U (closureIso K))
end
end PhaseNineteen

#check @PhaseNineteen.closureIso
#print axioms PhaseNineteen.closureIso
#check @PhaseNineteen.groupIso
#print axioms PhaseNineteen.groupIso
