import Visible16
open Matrix TauCeti TauCeti.ContCohomology MasseyResearch PhaseFourteen NumberField GroundTheory.Global
namespace PhaseSixteen
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance] scalarAct scalarCont
variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] {p : ℕ} [Fact p.Prime]
    {n : ℕ} {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ) (S : PrefixInterval n)
    (r : L →ₜ* G)

theorem lower (m : ℕ) (v : BlockSpace D S) (bound : ∀ j : S.indices, m < j.val.val → v j=0)
    (g : G) (i : S.indices) (hi : m ≤ i.val.val) : (g • v - v : BlockSpace D S) i=0 := by
  change (∑ j : S.indices,blockMatrix D S g i j*v j) - v i=0
  rw [Finset.sum_eq_single i]
  · rw [(blockUnitriangular D S g).2 i,one_mul,sub_self]
  · intro j _ hj
    by_cases h : m < j.val.val
    · rw [bound j h,mul_zero]
    have lt : j < i := lt_of_le_of_ne (show j ≤ i from (le_of_not_gt h).trans hi) hj
    rw [(blockUnitriangular D S g).1 lt,zero_mul]
  · simp

theorem rowDetect (inj : Function.Injective (pullChar (p:=p) r))
    (f : Z1 G (InternalHom G (BlockSpace D S) (ZMod p))) (zero : ∀ g, f.val (r g)=0) : f.val=0 := by
  have step (m : ℕ) (v : BlockSpace D S) (bound : ∀ j : S.indices, m ≤ j.val.val → v j=0)
      (g : G) : (f.val g).toAddMonoidHom v=0 := by
    induction m generalizing v g with
    | zero =>
      have hv : v=0 := funext (fun j => bound j (Nat.zero_le _))
      rw [hv,map_zero]
    | succ m ih =>
      let a : scalarChars p G := ⟨fun h => (f.val h).toAddMonoidHom v,
        (continuous_of_discreteTopology (f:=fun z : InternalHom G (BlockSpace D S) (ZMod p) => z.toAddMonoidHom v)).comp
          (mem_Z1_iff.mp f.property).1, by
            intro x y
            dsimp only
            rw [(mem_Z1_iff.mp f.property).2]
            change (f.val y).toAddMonoidHom (x⁻¹ • v)+(f.val x).toAddMonoidHom v=_
            have e := ih _ (lower D S m v bound x⁻¹) y
            rw [map_sub] at e
            rw [sub_eq_zero.mp e,add_comm]⟩
      have hz : a=0 := by
        apply inj
        rw [map_zero]
        apply Subtype.ext
        funext h
        change (f.val (r h)).toAddMonoidHom v = 0
        rw [zero];rfl
      exact congrArg (fun x : scalarChars p G => x.val g) hz
  funext g
  apply InternalHom.ext;apply AddMonoidHom.ext;intro v
  exact step (n+1) v (fun j h => False.elim (j.val.isLt.not_ge h)) g

theorem blockInjective (inj : Function.Injective (pullChar (p:=p) r))
    (x : H1 G (InternalHom G (BlockSpace D S) (ZMod p))) (loc : localRestrictionOne r x=0) : x=0 := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective x
  let M := InternalHom G (BlockSpace D S) (ZMod p)
  have eq : ∃ b : M, ∀ g, r g • b - b = f.val (r g) := by
    letI := restrictAction M r
    letI : ContinuousSMul L M := ⟨(continuous_smul (M:=G) (X:=M)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    change localRestrictionOne r (f : H1 G M)=0 at loc
    rw [localRestrictionOne,explicitMap1_mk,H1pi_eq_zero_iff,mem_B1_iff] at loc
    exact loc
  obtain ⟨b,hb⟩ := eq
  let d : Z1 G M := ⟨d0 G M b,B1_le_Z1 G M (d0_mem_B1 b)⟩
  have z := rowDetect D S r inj (f-d) (fun g => sub_eq_zero.mpr (hb g).symm)
  apply H1pi_eq_zero_iff.mpr
  exact mem_B1_iff.mpr ⟨b,fun g => (sub_eq_zero.mp (show f.val g - d.val g=0 from congrFun z g)).symm⟩

theorem ontoDetected {J : Type} {H : J → Type} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
    [∀ j, IsTopologicalGroup (H j)] (ψ : ∀ j, H j →ₜ* G) (j : J)
    (inj : Function.Injective (pullChar (p:=p) (ψ j))) (hn : 3 ≤ n) :
    Function.Surjective (pushShaOne ψ (projectedDual (ZMod p) (sequenceZM D hn))) := by
  intro y
  refine ⟨0,?_⟩
  rw [map_zero]
  apply Subtype.ext
  exact (blockInjective D (prefixM n hn) (ψ j) inj y.val
    (AddSubgroup.mem_iInf.mp y.property j)).symm

theorem lastCorrection [NeZero n] (a : Fin n → scalarChars p G) (E : DefiningSystem G (ZMod p) n (fun i => (a i).val))
    (hn : 3 ≤ n) (last : pullChar r (a (lastIndex hn))=0) :
    correctionWorks a E hn r 0 := by
  have z (g : L) : (a (lastIndex hn)).val (r g)=0 := congrArg (fun b : scalarChars p L => b.val g) last
  simpa only [correctionWorks,Submodule.coe_zero,Pi.zero_apply,zero_mul,sub_zero] using lastZeroPrimitive E hn r z

variable {K : FiniteSubfield} [DecidableEq (Places K.1)] (e : placeEmbeddings K.1)
    (par : Odd p ∨ IsTotallyComplex K.1) (roots : hasRoots K.1 p)
    (V : Finset (Places K.1)) (above : primesOverP K.1 p ⊆ V)
include par roots above in
theorem detectedStage (existsV : V.Nonempty)
    (detect : ∀ v ∈ V, Function.Injective (pullChar (p:=p) (restrictedLoc K.1 e (↑V) (.inl v)))) :
    vanishingAt p (GalS K.1 V) := by
  classical
  intro m hm xs ds
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨E⟩ := ds
  let a : Fin m → scalarChars p (GalS K.1 V) := fun i =>
    ⟨xs i,E.continuous_adjacent i,E.adjacent_mul (by omega) i⟩
  by_cases hz : a ⟨0,by omega⟩ = 0
  · exact zeroEntryVanishing E ⟨0,by omega⟩ (congrArg Subtype.val hz)
  apply preparedAt e par roots V above hm E _ 0
  · rintro ⟨j,hj⟩
    rw [map_zero]
    cases j with
    | inl v =>
      have vis : pullChar (restrictedLoc K.1 e (↑V) (.inl v)) (a ⟨0,by omega⟩) ≠ 0 :=
        fun z => hz (detect v hj (z.trans (map_zero _).symm))
      exact arbitraryVisibleCorrection a E hm _ (allCup (.inl v)) vis 0
    | inr w =>
      let φ := restrictedLoc K.1 e (↑V) (.inr w)
      have last : pullChar φ (a (lastIndex hm))=0 := zeroAtInfinity par w _
      exact lastCorrection φ a E hm last
  · obtain ⟨v,hv⟩ := existsV
    exact ontoDetected E (selectedLoc e (↑V)) ⟨.inl v,hv⟩ (detect v hv) hm
end
end PhaseSixteen
#check @PhaseSixteen.lower
#print axioms PhaseSixteen.lower
#check @PhaseSixteen.rowDetect
#print axioms PhaseSixteen.rowDetect
#check @PhaseSixteen.blockInjective
#print axioms PhaseSixteen.blockInjective
#check @PhaseSixteen.ontoDetected
#print axioms PhaseSixteen.ontoDetected
#check @PhaseSixteen.lastCorrection
#print axioms PhaseSixteen.lastCorrection
#check @PhaseSixteen.detectedStage
#print axioms PhaseSixteen.detectedStage
