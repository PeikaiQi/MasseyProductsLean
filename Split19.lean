import RootCoeff19
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 155000
set_option quotPrecheck false
set_option linter.all false
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open GroundTheory.Global GroundTheory.ProfCoh NumberField IsDedekindDomain
open MasseyResearch PhaseThirteen PhaseFourteen PhaseFifteen PhaseEighteen
namespace PhaseNineteen
noncomputable section

set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
  (e : placeEmbeddings K) (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
theorem sumInvariant (B A : Finset (Places K)) (dis : Disjoint B A) (f : ↥(B ∪ A : Finset _) → rationalInvariant)
    (i : InfinitePlace K → rationalInvariant) :
    (∑ j : oldPlaceIndex B, Sum.elim (fun v => f (finiteSplit B A dis (.inl v))) i j) +
      ∑ v : ↥A, f (finiteSplit B A dis (.inr v)) =
      (∑ v, f v) + ∑ w, i w := by
  rw [← Equiv.sum_comp (finiteSplit B A dis) f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  abel

theorem splitAbstract (B T : Finset (Places K)) (dis : Disjoint B T) (Y : allPlaces K → Type) [∀ k, AddCommGroup (Y k)] [∀ k, Module (ZMod p) (Y k)]
    (H : Type) (ly : H → ∀ k,Y k) (hy : ∀ w : InfinitePlace K, ∀ y : Y (.inr w),y=0)
    (X : allPlaces K → Type) [∀ k, AddCommGroup (X k)] (Z : Type) (s : ∀ k,Z → X k)
    (small : ∀ w : InfinitePlace K, Subsingleton (X (.inr w)))
    (R : (v : ↥(B ∪ T : Finset _)) → X (.inl v.val) ≃+ Module.Dual (ZMod p) (Y (.inl v.val)))
    (lifts : ∀ x : ∀ v : ↥(B ∪ T : Finset _), X (.inl v.val),
      (∀ y : H, ∑ v, rationalInvariantMap (R v (x v)
        (ly y (.inl v.val))) = 0) →
        ∃ z : Z, ∀ v : ↥(B ∪ T : Finset _), s (.inl v.val) z = x v) :
    ∃ (P : ∀ j : oldPlaceIndex B, X (actualPlace j) ≃+ Module.Dual (ZMod p) (Y (actualPlace j)))
      (Q : ∀ v : ↥T, X (.inl v.val) ≃+ Module.Dual (ZMod p) (Y (.inl v.val))),
    ∀ (b : (j : oldPlaceIndex B) → X (actualPlace j)) (c : (v : ↥T) → X (.inl v.val)),
    (∀ y : H,(∑ j,rationalInvariantMap (P j (b j) (ly y (actualPlace j))))+
      ∑ v : ↥T,rationalInvariantMap (Q v (c v) (ly y (.inl v.val)))=0) →
    ∃ z : Z,(∀ j,s (actualPlace j) z=b j) ∧ ∀ v : ↥T,s (.inl v.val) z=c v := by
  classical
  let W := B ∪ T
  let i : ↥B → ↥W := fun v => ⟨v.val,Finset.mem_union_left _ v.property⟩
  let j : ↥T → ↥W := fun v => ⟨v.val,Finset.mem_union_right _ v.property⟩
  let inf (w : InfinitePlace K) :
      X (.inr w) ≃+ Module.Dual (ZMod p) (Y (.inr w)) := by
    haveI := small w
    haveI : Subsingleton (Y (.inr w)) :=
      ⟨fun x y => (hy w x).trans (hy w y).symm⟩
    exact { toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => Subsingleton.elim _ _,
            right_inv := fun _ => Subsingleton.elim _ _, map_add' := fun _ _ => Subsingleton.elim _ _ }
  let P : ∀ j : oldPlaceIndex B, X (actualPlace j) ≃+ Module.Dual (ZMod p) (Y (actualPlace j)) :=
    assemble (B:=B) (fun k => X k ≃+
      Module.Dual (ZMod p) (Y k)) (fun v => R (i v)) inf
  refine ⟨P,fun v => R (j v),?_⟩
  intro b c ann
  let read (v : ↥B) : X (.inl v.val) := b (.inl v)
  let x (v : ↥W) : X (.inl v.val) :=
    if hv : v.val ∈ B then read ⟨v.val,hv⟩
    else c ⟨v.val,(Finset.mem_union.mp v.property).resolve_left hv⟩
  have xi (v : ↥B) : x (i v) = read v := by dsimp only [x,i]; rw [dif_pos v.property]
  have xj (v : ↥T) : x (j v) = c v :=
    by dsimp only [x,j]; rw [dif_neg (fun hv => Finset.disjoint_left.mp dis hv v.property)]
  have lifted := lifts x (fun y => by
    let f := fun v : ↥W => rationalInvariantMap (R v (x v) (ly y (.inl v.val)))
    have hs := sumInvariant B T dis f (fun _ => 0)
    rw [Finset.sum_const_zero,add_zero] at hs
    refine hs.symm.trans (Eq.trans ?_ (ann y))
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro k _
      cases k with
      | inl v =>
        dsimp only [Sum.elim_inl]
        exact congrArg (fun u => rationalInvariantMap (R (i v) u
          (ly y (.inl v.val)))) (xi v)
      | inr w =>
        dsimp only [Sum.elim_inr]
        symm
        have eq : ly y (actualPlace (B:=B) (.inr w)) = 0 := hy w _
        rw [eq,map_zero,map_zero]
    · apply Finset.sum_congr rfl
      intro v _
      exact congrArg (fun u => rationalInvariantMap (R (j v) u
        (ly y (.inl v.val)))) (xj v))
  let z := lifted.choose
  have hz := lifted.choose_spec
  refine ⟨z,?_,fun v => (hz (j v)).trans (xj v)⟩
  intro k
  cases k with
  | inl v => exact (hz (i v)).trans (xi v)
  | inr w => exact (small w).elim _ _

theorem splitLift (B T : Finset (Places K)) [DistribMulAction (GalS K (B∪T : Finset _)) A]
    [ContinuousSMul (GalS K (B∪T : Finset _)) A] (dis : Disjoint B T)
    (odd : Odd p) (par : archCoprime K p) (kill : ∀ x : A,p • x=0)
    (ar : finiteLift (p:=p) e (B∪T) A) : rationalFiniteTate (p:=p) e B T A := by

  let W := B ∪ T
  have small (w : InfinitePlace K) : Subsingleton (mixedLocal e A W (.inr w)) := by
    obtain ⟨fin,cop⟩ := archOrder par w
    haveI : Finite (AbsoluteGaloisGroup (placeField K (.inr w))) := fin
    exact localTrivial (restrictedLoc K e (↑W) (.inr w)) kill cop

  exact splitAbstract (p:=p) B T dis (fun k => scalarChars p (AbsoluteGaloisGroup (placeField K k)))
    (globalChars p K (↑W)) (fun y k => pullChar (restrictedLoc K e (↑W) k) y)
    (fun w => zeroOld B (Or.inl odd) w) (mixedLocal e A W) (H1 (GalS K W) A)
    (fun k z => localRestrictionOne (restrictedLoc K e (↑W) k) z) small ar.choose ar.choose_spec
end
end PhaseNineteen
#check @PhaseNineteen.sumInvariant
#print axioms PhaseNineteen.sumInvariant
#check @PhaseNineteen.splitAbstract
#print axioms PhaseNineteen.splitAbstract
#check @PhaseNineteen.splitLift
#print axioms PhaseNineteen.splitLift
