import Applications18
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
open TauCeti.RestrictedRamification PhaseSixteen PhaseSeventeen

attribute [local instance 2000] Rep.hV2
attribute [local instance] PhaseThirteen.bundledDiscrete
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {J : Type} {H : J → Type} [∀ i,Group (H i)] [∀ i,TopologicalSpace (H i)]
    [∀ i,IsTopologicalGroup (H i)] [∀ i,CompactSpace (H i)] [Fintype J] (s : ∀ i,H i →ₜ* G)
    {p : ℕ} [Fact p.Prime] (D M : Rep.{0} (ULift.{0} ℤ) G)
    [IsDiscreteRep D] [Finite D] [IsDiscreteRep M] [Finite M]
    [IsDiscreteRep (dualRep D M)]
theorem bidualStage (hd : Nonempty (D ≃+ ZMod p)) (kill : ∀ x : M,p • x=0)
    (data : shaData s D p) :
    Nonempty (ptSha s M 2 ≃+ (ptSha s (dualRep D M) 1 →+ ZMod p)) := by
  let A := dualRep D M
  let _ : Finite A := finite_dualRep
  let _ : IsDiscreteRep (dualRep D A) := isDiscreteRep_dualRep D A
  let i : M ≅ dualRep D A := Rep.isoOfBijective (toDualDual D M) (bijective_toDualDual hd kill)
  have ka : ∀ x : A,p • x=0 := nsmul_dualRep_eq_zero_of_nsmul kill
  obtain ⟨_,_,t,pt⟩ := data
  refine ⟨transportPerfect (kernelIso s i 2) (AddEquiv.refl _) (ptShaPairing s D A t).flip (pt A ka) ?_⟩
  intro y
  apply Subtype.ext
  exact nsmul_cohomology_eq_zero A ka 1 y.val
end
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime]
  (e : placeEmbeddings K.1) (V : Finset (Places K.1))
  (odd : Odd p)
  (cover : ∀ v : Places K.1, (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ V)


local notation "OmegaQ" => AlgebraicClosure ℚ
local notation "C" => IsAlgClosure.equiv K.1 (SeparableClosure K.1) OmegaQ
local notation "gc" => autChange (stageIso (↑V : Set (Places K.1)) C)
local notation "lc" => fun v : ↥V => autChange (localCongr (K:=K) v.val)
local notation "φ" => gsFinFamily (F:=K.1) (Ω:=OmegaQ) (↑V) (fun v => finiteChoice (K:=K) e v.val)


local notation "G" => galUnramifiedOutside K.1 OmegaQ (↑V)
local notation "D" => gsRoots (K:=K) (↑V) p
local notation "Γ" => GalS K.1 (↑V)
include odd cover in
theorem twistedAt (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [Finite M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] (kill : ∀ x : M,p • x=0) :
    let _ : DistribMulAction G M := restrictAction M (gc).symm.toContinuousMonoidHom
    let _ : ContinuousSMul G M := changedContinuous (M:=M) (gc).symm
    let _ : Finite (bundled G M) := inferInstanceAs (Finite M)
    let _ : IsDiscreteRep (dualRep D (bundled G M)) := isDiscreteRep_dualRep D (bundled G M)
    Nonempty (shaTwo (selectedLoc e (↑V)) M ≃+ (ptSha φ (dualRep D (bundled G M)) 1 →+ ZMod p)) := by
  let _ : DistribMulAction G M := restrictAction M (gc).symm.toContinuousMonoidHom
  let _ : ContinuousSMul G M := changedContinuous (M:=M) (gc).symm
  let _ : Finite (bundled G M) := inferInstanceAs (Finite M)
  let _ : IsDiscreteRep (dualRep D (bundled G M)) := isDiscreteRep_dualRep D (bundled G M)
  have hd : Nonempty (D ≃+ ZMod p) := nonempty_addEquiv_gsRoots_of_mem (K:=K) (↑V) cover
  let _ : Finite D := finite_of_nonempty_addEquiv hd
  have rt := bidualStage (p:=p) φ D (bundled G M) hd (fun x => kill x)
    (concreteSha (K:=K) (↑V) (fun v => finiteChoice (K:=K) e v.val) cover (Or.inl odd))
  exact ⟨(stageTwo (p:=p) (F:=G) (M:=M) (N:=M) e V (ordinaryArch (K:=K) (Or.inl odd)) φ (gc).symm
    (fun v => (localIso (K:=K) V v).symm) (backwards e V) kill (AddEquiv.refl M)
    (fun _ _ => rfl) (Iso.refl (bundled G M))).trans (Classical.choice rt)⟩

end
end PhaseEighteen

#check @PhaseEighteen.bidualStage
#print axioms PhaseEighteen.bidualStage
#check @PhaseEighteen.twistedAt
#print axioms PhaseEighteen.twistedAt
