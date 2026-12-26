import Mixed18
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {J : Type} {H : J → Type} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
  [∀ j, IsTopologicalGroup (H j)] [∀ j, CompactSpace (H j)] (r : ∀ j,H j →ₜ* G) [Fintype J]
  {I : Type} {R : I → Type} [∀ i, Group (R i)] [∀ i, TopologicalSpace (R i)]
  [∀ i, IsTopologicalGroup (R i)] [∀ i, CompactSpace (R i)] [∀ i, Fintype (R i)] (u : ∀ i,R i →ₜ* G) [Fintype I]

variable {p : ℕ} [Fact p.Prime] (D : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep D] [Finite D]
  (t : tateCompactCohomologyRes r u D 3 →+ ZMod p)
def evenInput : Prop :=
  ∀ (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A] [Finite A],
    (∀ a : A,p • a = 0) → Function.Bijective (ptTShaPairing r u D A t).flip
def evenData {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {J : Type} {H : J → Type} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
  [∀ j, IsTopologicalGroup (H j)] [∀ j, CompactSpace (H j)] (r : ∀ j,H j →ₜ* G) [Fintype J]
  {I : Type} {R : I → Type} [∀ i, Group (R i)] [∀ i, TopologicalSpace (R i)]
  [∀ i, IsTopologicalGroup (R i)] [∀ i, CompactSpace (R i)] [∀ i, Fintype (R i)] (u : ∀ i,R i →ₜ* G) [Fintype I]
  (A : Rep.{0} (ULift.{0} ℤ) G) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ hd : IsDiscreteRep A, letI := hd;
    ∃ hf : Finite A, letI := hf;
    ∃ (t : tateCompactCohomologyRes r u A 3 →+ ZMod p), evenInput r u A t
end
section
variable {p : ℕ} [Fact p.Prime]
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) :=
  DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
attribute [local instance] rootsAction bundledDiscrete
variable {K : Type} [Field K] [NumberField K]
  (e : placeEmbeddings K) (V : Finset (Places K))
  {k L : Type} [Field k] [Field L] [Algebra k L] [IsGalois k L]
  {J : ↥V → Type} [∀ i, Group (J i)] [∀ i, TopologicalSpace (J i)]
  [∀ i, IsTopologicalGroup (J i)] [∀ i, CompactSpace (J i)]
  (s : ∀ i, J i →ₜ* Gal(L/k)) (a : Gal(L/k) ≃ₜ* GalS K (↑V))
  {R : RealIndex K → Type} [∀ i, Group (R i)] [∀ i, TopologicalSpace (R i)]
  [∀ i, IsTopologicalGroup (R i)] [∀ i, CompactSpace (R i)] [∀ i, Fintype (R i)]
  [Fintype (RealIndex K)] (u : ∀ i, R i →ₜ* Gal(L/k))
  (cR : ∀ i, R i ≃ₜ* AbsoluteGaloisGroup (placeField K (.inr i.val)))
  (sqR : ∀ i y, a (u i y) = realLoc e V i (cR i y))
  (b : ∀ i, J i ≃ₜ* AbsoluteGaloisGroup (placeField K (.inl i.val)))
  (sq : ∀ i y, a (s i y) = finiteLoc e V i (b i y))
local notation "Γ" => GalS K (↑V)
local notation "Δ" => Gal(L/k)
local notation "μ" => bundled Δ (rootModule p L)

include sqR sq in
theorem evenPaired (h : hasRoots k p) (data : evenData s u μ p)
    {n : ℕ} (hn : 3 ≤ n) {χ : Fin n → Γ → ZMod p} (D : DefiningSystem Γ (ZMod p) n χ) :
    prefixGlobalPairing e (↑V) D hn := by
  obtain ⟨hd,hf,t,pt⟩ := data
  let M := BlockSpace D (prefixM n hn)
  let W := smallRow D hn
  let g : M →+[Γ] W := (sequenceZM D hn).projDistribMulActionHom
  letI : DistribMulAction Δ M := restrictAction M a.toContinuousMonoidHom
  letI : DistribMulAction Δ W := restrictAction W a.toContinuousMonoidHom
  letI : ContinuousSMul Δ M := changedContinuous (M:=M) a
  letI : ContinuousSMul Δ W := changedContinuous (M:=W) a
  let g' := changeArrow a g
  let X := InternalHom Δ M (ZMod p)
  let Y := InternalHom Δ W (ZMod p)
  let f' : Y →+[Δ] X := InternalHom.precomp Δ g' (N:=ZMod p)
  let A := bundled Δ X
  let B := bundled Δ Y
  letI : Finite A := inferInstanceAs (Finite X)
  letI : Finite B := inferInstanceAs (Finite Y)
  letI : IsDiscreteRep (dualRep μ A) := isDiscreteRep_dualRep μ A
  letI : IsDiscreteRep (dualRep μ B) := isDiscreteRep_dualRep μ B
  let i := rootIso h L M
  let j := rootIso h L W
  let c := retag (p:=p) Γ Δ M
  let d := retag (p:=p) Γ Δ W
  have hc := retagAct (p:=p) (M:=M) a
  have hw := retagAct (p:=p) (M:=W) a
  have km := killPrime (p:=p) (A:=M)
  have kw := killPrime (p:=p) (A:=W)
  have ea : ∀ (g : Δ) (x : M), (AddEquiv.refl M) (a g • x) = g • (AddEquiv.refl M) x := fun _ _ => rfl
  have eb : ∀ (g : Δ) (x : W), (AddEquiv.refl W) (a g • x) = g • (AddEquiv.refl W) x := fun _ _ => rfl
  refine transportPrefix (p:=p) e (↑V) D hn
    (mixedTwo e V s a u cR sqR b sq km (AddEquiv.refl M) ea i)
    (mixedOne e V s a u cR sqR b sq homPrime c hc)
    (mixedTwo e V s a u cR sqR b sq kw (AddEquiv.refl W) eb j)
    (mixedOne e V s a u cR sqR b sq homPrime d hw)
    (ptTShaPairing s u μ A t) (ptTShaPairing s u μ B t)
    (pt A homPrime) (pt B homPrime)
    (modifiedOn V s u (bundledMap f') 1) (modifiedOn V s u (dualMap μ (bundledMap f')) 2) ?_ ?_ ?_
  · exact mixedSquareOne e V s a u cR sqR b sq homPrime d hw homPrime c hc
      (InternalHom.precomp Γ g (N:=ZMod p)) f' (fun _ => rfl)
  · exact mixedSquareTwo e V s a u cR sqR b sq km (AddEquiv.refl M) ea kw (AddEquiv.refl W) eb
      i j g g' (fun _ => rfl) _ (rootIsoSquare h g')
  · exact PhaseTwelve.realAdjoint s u μ t B A (bundledMap f')
end
end
end PhaseEighteen
#check @PhaseEighteen.evenInput
#print axioms PhaseEighteen.evenInput
#check @PhaseEighteen.evenData
#print axioms PhaseEighteen.evenData
#check @PhaseEighteen.evenPaired
#print axioms PhaseEighteen.evenPaired
