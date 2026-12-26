import Prefix15
import Retag15
open TauCeti TauCeti.ContCohomology MasseyResearch PhaseThirteen GroundTheory.ProfCoh CategoryTheory
namespace PhaseFifteen
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 200000
set_option quotPrecheck false
variable {p : ℕ} [Fact p.Prime]
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) :=
  DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
attribute [local instance] rootsAction bundledDiscrete
variable {K : Type} [Field K] [NumberField K]
  (e : placeEmbeddings K) (V : Finset (Places K)) (par : archCoprime K p)
  {k L : Type} [Field k] [Field L] [Algebra k L] [IsGalois k L]
  {J : ↥V → Type} [∀ i, Group (J i)] [∀ i, TopologicalSpace (J i)]
  [∀ i, IsTopologicalGroup (J i)] [∀ i, CompactSpace (J i)]
  (s : ∀ i, J i →ₜ* Gal(L/k)) (a : Gal(L/k) ≃ₜ* GalS K (↑V))
  (b : ∀ i, J i ≃ₜ* AbsoluteGaloisGroup (placeField K (.inl i.val)))
  (sq : ∀ i y, a (s i y) = finiteLoc e V i (b i y))
local notation "Γ" => GalS K (↑V)
local notation "Δ" => Gal(L/k)
local notation "μ" => bundled Δ (rootModule p L)

include par sq in
theorem pairedAt (h : hasRoots k p) (data : shaData s μ p)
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
    (stageTwo e V par s a b sq km (AddEquiv.refl M) ea i)
    (stageOne e V par s a b sq homPrime c hc)
    (stageTwo e V par s a b sq kw (AddEquiv.refl W) eb j)
    (stageOne e V par s a b sq homPrime d hw)
    (ptShaPairing s μ A t) (ptShaPairing s μ B t)
    (pt A homPrime) (pt B homPrime)
    (onKernel s (bundledMap f') 1) (onKernel s (dualMap μ (bundledMap f')) 2) ?_ ?_ ?_
  · exact stageSquareOne e V par s a b sq homPrime d hw homPrime c hc
      (InternalHom.precomp Γ g (N:=ZMod p)) f' (fun _ => rfl)
  · exact stageSquareTwo e V par s a b sq km (AddEquiv.refl M) ea kw (AddEquiv.refl W) eb
      i j g g' (fun _ => rfl) _ (rootIsoSquare h g')
  · exact PhaseTwelve.shaAdjoint s μ t B A (bundledMap f')
end
end PhaseFifteen
#check @PhaseFifteen.pairedAt
#print axioms PhaseFifteen.pairedAt
