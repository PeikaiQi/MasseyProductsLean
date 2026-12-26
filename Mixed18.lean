import Arch18
import Modified15
import RealAdjoint
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.all false
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen NumberField IsDedekindDomain CategoryTheory
namespace PhaseEighteen
noncomputable section

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {A B C : AddSubgroup X} {D E F : AddSubgroup Y}
def keepBoth (ha : A=B⊓C) (hd : D=E⊓F) (f : B ≃+ E) (g : C ≃+ F)
    (fw : ∀ x hx hy,(f ⟨x,hx⟩).val=(g ⟨x,hy⟩).val)
    (bw : ∀ y hx hy,(f.symm ⟨y,hx⟩).val=(g.symm ⟨y,hy⟩).val) : A ≃+ D where
  toFun x := by
    have h : x.val ∈ B⊓C := ha ▸ x.property
    refine ⟨(f ⟨x.val,h.1⟩).val,?_⟩
    rw [hd]
    exact ⟨(f _).property, (fw x.val h.1 h.2).symm ▸ (g ⟨x.val,h.2⟩).property⟩
  invFun y := by
    have h : y.val ∈ E⊓F := hd ▸ y.property
    refine ⟨(f.symm ⟨y.val,h.1⟩).val,?_⟩
    rw [ha]
    exact ⟨(f.symm _).property,(bw y.val h.1 h.2).symm ▸ (g.symm ⟨y.val,h.2⟩).property⟩
  left_inv x := Subtype.ext (congrArg (fun z : B => z.val) (f.symm_apply_apply ⟨x.val,(show x.val ∈ B⊓C from ha ▸ x.property).1⟩))
  right_inv y := Subtype.ext (congrArg (fun z : E => z.val) (f.apply_symm_apply ⟨y.val,(show y.val ∈ E⊓F from hd ▸ y.property).1⟩))
  map_add' x y := Subtype.ext (congrArg (fun z : E => z.val) (map_add f
    ⟨x.val,(show x.val ∈ B⊓C from ha ▸ x.property).1⟩
    ⟨y.val,(show y.val ∈ B⊓C from ha ▸ y.property).1⟩))
end

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  (e : placeEmbeddings K) (V : Finset (Places K)) 
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {J : ↥V → Type} [∀ i, Group (J i)] [∀ i, TopologicalSpace (J i)]
  [∀ i, IsTopologicalGroup (J i)] [∀ i, CompactSpace (J i)]
  {R : RealIndex K → Type} [∀ i, Group (R i)] [∀ i, TopologicalSpace (R i)]
  [∀ i, IsTopologicalGroup (R i)] [∀ i, CompactSpace (R i)]
  (s : ∀ i, J i →ₜ* F) (a : F ≃ₜ* GalS K (↑V))
  [Fintype (RealIndex K)] [∀ i,Fintype (R i)] (t : ∀ i, R i →ₜ* F)
  (cR : ∀ i, R i ≃ₜ* AbsoluteGaloisGroup (placeField K (.inr i.val)))
  (sqR : ∀ i y, a (t i y) = realLoc e V i (cR i y))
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


def mixedOne : shaOne (selectedLoc e (↑V)) M ≃+ ptTSha s t (bundled F N) 1 :=
  keepBoth (keepOne e V M k) (modifiedIntersection s (bundled F N) t 1)
    ((moveOne (finiteLoc e V) s a b sq c hc).trans (bundleOne s N))
    ((moveOne (realLoc e V) t a cR sqR c hc).trans (bundleOne t N))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

def mixedTwo (i : bundled F N ≅ A) : shaTwo (selectedLoc e (↑V)) M ≃+ ptTSha s t A 2 :=
  keepBoth (keepTwo e V M k) (show ptTSha s t A 2 = ptSha s A 2 ⊓ ptSha t A 2 by
    ext x
    rw [mem_ptTSha,AddSubgroup.mem_inf,mem_ptSha,mem_ptSha]; exact Prod.ext_iff)
    (((moveTwo (finiteLoc e V) s a b sq c hc).trans (bundleTwo s N)).trans (kernelIso s i 2))
    (((moveTwo (realLoc e V) t a cR sqR c hc).trans (bundleTwo t N)).trans (kernelIso t i 2))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

def modifiedOn (f : A ⟶ B) (n : ℕ) : ptTSha s t A n →+ ptTSha s t B n :=
  AddMonoidHom.mk' (fun x => ⟨_,PhaseTwelve.realStable s t A B f x⟩)
    (fun x y => Subtype.ext (map_add (cohomologyMap f n).hom x.val y.val))

theorem mixedSquareOne (f : M →+[(GalS K (↑V))] W) (g : N →+[F] Z) (h : ∀ x, d (f x) = g (c x)) (x : shaOne (selectedLoc e (↑V)) M) :
    mixedOne e V s a t cR sqR b sq l d hd (pushShaOne (selectedLoc e (↑V)) f x) =
      modifiedOn V s t (bundledMap g) 1 (mixedOne e V s a t cR sqR b sq k c hc x) := by
  let y : shaOne (finiteLoc e V) M := ⟨x.val,(show x.val ∈ shaOne (finiteLoc e V) M ⊓ shaOne (realLoc e V) M by rw [← keepOne e V M k];exact x.property).1⟩
  apply Subtype.ext
  exact congrArg (fun z : ptSha s (bundled F Z) 1 => z.val) ((congrArg (bundleOne s Z) (moveSquareOne (finiteLoc e V) s a b sq c hc d hd f g h y)).trans
    (bundleOneSquare s g (moveOne (finiteLoc e V) s a b sq c hc y)))

def finitePart (x : ptTSha s t A 2) : ptSha s A 2 :=
  ⟨x.val,(mem_ptSha s A _).mpr (congrArg Prod.fst ((mem_ptTSha s t A _).mp x.property))⟩
def onlyFinite (k : ∀ x : M,p • x=0) (x : shaTwo (selectedLoc e (↑V)) M) : shaTwo (finiteLoc e V) M :=
  ⟨x.val,(show x.val ∈ shaTwo (finiteLoc e V) M ⊓ shaTwo (realLoc e V) M by rw [← keepTwo e V M k];exact x.property).1⟩
theorem projMix (i : bundled F N ≅ A) (x : shaTwo (selectedLoc e (↑V)) M) :
    finitePart V s t (mixedTwo e V s a t cR sqR b sq k c hc i x) =
    onKernel s i.hom 2 (bundleTwo s N (moveTwo (finiteLoc e V) s a b sq c hc (onlyFinite e V k x))) := rfl
theorem projMap (z : A ⟶ B) (x : ptTSha s t A 2) :
    finitePart V s t (modifiedOn V s t z 2 x) = onKernel s z 2 (finitePart V s t x) := rfl
theorem projPush (f : M →+[(GalS K (↑V))] W) (x : shaTwo (selectedLoc e (↑V)) M) :
    onlyFinite e V l (pushShaTwo (selectedLoc e (↑V)) f x) = pushShaTwo (finiteLoc e V) f (onlyFinite e V k x) := by
  apply Subtype.ext
  exact Eq.trans (b:=explicitCoeff2 (GalS K V) M f continuous_of_discreteTopology x.val) rfl rfl

theorem mixedSquareTwo (i : bundled F N ≅ A) (j : bundled F Z ≅ B)
    (f : M →+[(GalS K (↑V))] W) (g : N →+[F] Z) (h : ∀ x, d (f x) = g (c x))
    (z : A ⟶ B) (comm : i.hom ≫ z = bundledMap g ≫ j.hom) (x : shaTwo (selectedLoc e (↑V)) M) :
    mixedTwo e V s a t cR sqR b sq l d hd j (pushShaTwo (selectedLoc e (↑V)) f x) =
      modifiedOn V s t z 2 (mixedTwo e V s a t cR sqR b sq k c hc i x) := by
  have inj : Function.Injective (finitePart (A:=B) V s t) :=
    fun _ _ eq => Subtype.ext (congrArg (fun z : ptSha s B 2 => z.val) eq)
  apply inj
  rw [projMix,projMap,projMix,projPush e V k l]
  let y := onlyFinite e V k x
  let w := moveTwo (finiteLoc e V) s a b sq c hc y
  have h₁ := (congrArg (bundleTwo s Z) (moveSquareTwo (finiteLoc e V) s a b sq c hc d hd f g h y)).trans
    (bundleTwoSquare s g w)
  refine (congrArg (onKernel s j.hom 2) h₁).trans ?_
  change onKernel s j.hom 2 (onKernel s (bundledMap g) 2 (bundleTwo s N w)) =
    onKernel s z 2 (onKernel s i.hom 2 (bundleTwo s N w))
  rw [← kernelCompose, ← kernelCompose, comm]

end
end PhaseEighteen
#check @PhaseEighteen.keepBoth
#print axioms PhaseEighteen.keepBoth
#check @PhaseEighteen.mixedOne
#print axioms PhaseEighteen.mixedOne
#check @PhaseEighteen.mixedTwo
#print axioms PhaseEighteen.mixedTwo
#check @PhaseEighteen.modifiedOn
#print axioms PhaseEighteen.modifiedOn
#check @PhaseEighteen.mixedSquareOne
#print axioms PhaseEighteen.mixedSquareOne
#check @PhaseEighteen.projMix
#print axioms PhaseEighteen.projMix
#check @PhaseEighteen.projMap
#print axioms PhaseEighteen.projMap
#check @PhaseEighteen.projPush
#print axioms PhaseEighteen.projPush
#check @PhaseEighteen.mixedSquareTwo
#print axioms PhaseEighteen.mixedSquareTwo
