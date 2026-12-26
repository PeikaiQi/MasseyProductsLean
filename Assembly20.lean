import Column20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch PhaseSeventeen
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section

variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)] (e : placeEmbeddings K.1)
theorem absoluteFromSeparation (no : ¬hasRoots K.1 p) (pt : rootPoitouTate (p:=p) e) :
    PhaseNineteen.absoluteClaim K.1 p := by
  intro n hn χ defined
  letI : NeZero n := ⟨by omega⟩
  let D := defined.some
  by_cases nz : χ ⟨0,by omega⟩=0
  · exact zeroEntryVanishing D _ nz
  obtain ⟨C,hC⟩ := eventualBlock (K:=K) e no D (prefixM n hn)
  obtain ⟨B,base,x,E,back⟩ := absoluteSystemStage hn D (C∪primesOverP K.1 p)
  have chars (i g) : (x i).val (stageProj B g)=χ i g := by
    have z := back i.castSucc i.succ g
    simpa only [E.entry_castSucc_succ,D.entry_castSucc_succ] using z
  have ha : x ⟨0,by omega⟩≠0 := fun h => nz (funext (fun g =>
    (chars ⟨0,by omega⟩ g).symm.trans (congrArg (fun z : globalChars p K.1 B => z.val (stageProj B g)) h)))
  obtain ⟨T,_,vis,sur⟩ := manuscriptApproximation (K:=K) e pt B (Finset.subset_union_right.trans base) _ ha
  let U := B∪T
  have bu : B⊆U := Finset.subset_union_left
  have h : (B:Set (Places K.1))⊆(U:Set (Places K.1)) := bu
  let tr := transition K.1 h
  let y := fun i => pullChar tr (x i)
  let F := restrictSystem x E tr
  have comp (g) : tr (stageProj U g)=stageProj B g := stageSquare bu g
  have ent (i j g) : F.entry i j (stageProj U g)=D.entry i j g :=
    (congrArg (E.entry i j) (comp g)).trans (back i j g)
  have good : MasseyContainsZero (fun i => (y i).val) := by
    refine correctedStage e B T hn y F (fun v hv => ?_) sur ?_
    · exact (charLocInflate (fun q => e (.inl q)) h (x ⟨0,by omega⟩) v).trans_ne (vis v hv)
    · have cu : C ⊆ U := (Finset.subset_union_left.trans base).trans bu
      letI : DistribMulAction (GalS K.1 U) (BlockSpace D (prefixM n hn)) := blockAction F (prefixM n hn)
      haveI : ContinuousSMul (GalS K.1 U) (BlockSpace D (prefixM n hn)) := blockContinuousAction F (prefixM n hn)
      apply hC U cu
      intro g a
      have mat : blockMatrix F (prefixM n hn) (stageProj U g)=blockMatrix D (prefixM n hn) g := by
        ext i j;by_cases eq : i=j <;> simp [blockMatrix,eq,ent]
      exact congrArg (fun m => Matrix.mulVec m a) mat
  have res := PhaseSixteen.pullZero17 (by omega) y (stageProj U) good
  have restore : (fun i g => (y i).val (stageProj U g)) = χ :=
    funext fun i => funext fun g => (congrArg (x i).val (comp g)).trans (chars i g)
  rw [restore] at res
  exact res
end
end PhaseTwenty
#check @PhaseTwenty.absoluteFromSeparation
#print axioms PhaseTwenty.absoluteFromSeparation
