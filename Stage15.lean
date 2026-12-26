import Infinity15
import Pull15
open TauCeti TauCeti.ContCohomology MasseyResearch PhaseThirteen
open GroundTheory.ProfCoh CategoryTheory
namespace PhaseFifteen
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  (e : placeEmbeddings K) (V : Finset (Places K)) (par : archCoprime K p)
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {J : ↥V → Type} [∀ i, Group (J i)] [∀ i, TopologicalSpace (J i)]
  [∀ i, IsTopologicalGroup (J i)] [∀ i, CompactSpace (J i)]
  (s : ∀ i, J i →ₜ* F) (a : F ≃ₜ* GalS K (↑V))
  (b : ∀ i, J i ≃ₜ* AbsoluteGaloisGroup (placeField K (.inl i.val)))
  (sq : ∀ i y, a (s i y) = finiteLoc e V i (b i y))



attribute [local instance] bundledDiscrete
variable {M N W Z : Type}
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (GalS K (↑V)) M] [ContinuousSMul (GalS K (↑V)) M]
  [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction F N] [ContinuousSMul F N]
  [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W] [DistribMulAction (GalS K (↑V)) W] [ContinuousSMul (GalS K (↑V)) W]
  [AddCommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z] [DistribMulAction F Z] [ContinuousSMul F Z]
  (k : ∀ x : M, p • x = 0) (c : M ≃+ N) (hc : ∀ g x, c (a g • x) = g • c x)
  (l : ∀ x : W, p • x = 0) (d : W ≃+ Z) (hd : ∀ g x, d (a g • x) = g • d x)
  {A B : Rep.{0} (ULift.{0} ℤ) F} [IsDiscreteRep A] [IsDiscreteRep B]

def stageOne : shaOne (selectedLoc e (↑V)) M ≃+ ptSha s (bundled F N) 1 :=
  ((idOnKernel (archShaOne e V M par k)).trans (moveOne (finiteLoc e V) s a b sq c hc)).trans (bundleOne s N)

def stageTwo (i : bundled F N ≅ A) : shaTwo (selectedLoc e (↑V)) M ≃+ ptSha s A 2 :=
  (((idOnKernel (archShaTwo e V M par k)).trans (moveTwo (finiteLoc e V) s a b sq c hc)).trans
    (bundleTwo s N)).trans (kernelIso s i 2)

theorem stageSquareOne (f : M →+[(GalS K (↑V))] W) (g : N →+[F] Z) (h : ∀ x, d (f x) = g (c x)) (x : shaOne (selectedLoc e (↑V)) M) :
    stageOne e V par s a b sq l d hd (pushShaOne (selectedLoc e (↑V)) f x) =
      onKernel s (bundledMap g) 1 (stageOne e V par s a b sq k c hc x) := by
  let y := idOnKernel (archShaOne e V M par k) x
  exact (congrArg (bundleOne s Z) (moveSquareOne (finiteLoc e V) s a b sq c hc d hd f g h y)).trans
    (bundleOneSquare s g (moveOne (finiteLoc e V) s a b sq c hc y))

theorem stageSquareTwo (i : bundled F N ≅ A) (j : bundled F Z ≅ B)
    (f : M →+[(GalS K (↑V))] W) (g : N →+[F] Z) (h : ∀ x, d (f x) = g (c x))
    (z : A ⟶ B) (comm : i.hom ≫ z = bundledMap g ≫ j.hom) (x : shaTwo (selectedLoc e (↑V)) M) :
    stageTwo e V par s a b sq l d hd j (pushShaTwo (selectedLoc e (↑V)) f x) =
      onKernel s z 2 (stageTwo e V par s a b sq k c hc i x) := by
  let y := idOnKernel (archShaTwo e V M par k) x
  let w := moveTwo (finiteLoc e V) s a b sq c hc y
  have h₁ := (congrArg (bundleTwo s Z) (moveSquareTwo (finiteLoc e V) s a b sq c hc d hd f g h y)).trans
    (bundleTwoSquare s g w)
  refine (congrArg (onKernel s j.hom 2) h₁).trans ?_
  change onKernel s j.hom 2 (onKernel s (bundledMap g) 2 (bundleTwo s N w)) =
    onKernel s z 2 (onKernel s i.hom 2 (bundleTwo s N w))
  rw [← kernelCompose, ← kernelCompose, comm]
end
end PhaseFifteen
#check @PhaseFifteen.stageOne
#print axioms PhaseFifteen.stageOne
#check @PhaseFifteen.stageTwo
#print axioms PhaseFifteen.stageTwo
#check @PhaseFifteen.stageSquareOne
#print axioms PhaseFifteen.stageSquareOne
#check @PhaseFifteen.stageSquareTwo
#print axioms PhaseFifteen.stageSquareTwo
