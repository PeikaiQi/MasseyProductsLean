import Dual15
open TauCeti TauCeti.ContCohomology
set_option linter.all false
set_option quotPrecheck false
noncomputable section
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K]
def ramifiedAndInfinite (B : Set (Places K)) : Set (allPlaces K) :=
  {j | match j with | .inl v => v ∈ B | .inr _ => True}
abbrev selectedLoc (e : placeEmbeddings K) (U : Set (Places K)) (v : ramifiedAndInfinite U) := restrictedLoc K e U v.val

variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
noncomputable abbrev arithmeticShaOne (T : Set (Places K)) (e : placeEmbeddings K)
    [DistribMulAction (GalS K T) A] [ContinuousSMul (GalS K T) A] :=
  shaOne (fun j : ramifiedAndInfinite T => restrictedLoc K e T j.val) A

def changeFunctional {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (e : X ≃+ Y) (p : ℕ) [Fact p.Prime] :
    (X →+ ZMod p) ≃+ (Y →+ ZMod p) where
  toFun f := f.comp e.symm.toAddMonoidHom
  invFun f := f.comp e.toAddMonoidHom
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' _ _ := rfl
end MasseyResearch
open GroundTheory.ProfCoh CategoryTheory TauCeti TauCeti.ContCohomology MasseyResearch NumberField
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  (e : placeEmbeddings K) (V : Finset (Places K))
abbrev finiteLoc (v : ↥V) :=
  selectedLoc e (↑V) (⟨.inl v.val,v.property⟩ : ramifiedAndInfinite (K:=K) (↑V))

def archCoprime (K : Type) [Field K] [NumberField K] (p : ℕ) :=
  p ≠ 2 ∨ ∀ v : InfinitePlace K,v.IsComplex

theorem archOrder (par : archCoprime K p) (v : InfinitePlace K) :
    Finite (AbsoluteGaloisGroup v.Completion) ∧
    p.Coprime (Nat.card (AbsoluteGaloisGroup v.Completion)) := by
  by_cases hc : v.IsComplex
  · haveI := complexPlaceTrivial v hc
    exact ⟨inferInstance,by rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩];simp⟩
  have h := realPlaceOrder v (v.isReal_or_isComplex.resolve_right hc)
  have hp := par.resolve_right (fun hh => hc (hh v))
  refine ⟨Nat.finite_of_card_ne_zero (h.trans_ne (by decide)),?_⟩
  rw [h]
  exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr
    (fun div => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp div))

variable (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (GalS K V) M] [ContinuousSMul (GalS K V) M]


theorem infArch {T : Type} [CompleteLattice T] (a : ramifiedAndInfinite (K:=K) (↑V) → T)
    (ha : ∀ v : InfinitePlace K, a ⟨.inr v,trivial⟩ = ⊤) :
    (⨅ j, a j) = ⨅ v : ↥V, a ⟨.inl v.val,v.property⟩ := by
  apply le_antisymm (le_iInf fun v => iInf_le a _)
  apply le_iInf
  rintro ⟨v,hv⟩
  cases v with
  | inl v => exact iInf_le (fun w : ↥V => a ⟨.inl w.val,w.property⟩) ⟨v,hv⟩
  | inr v => rw [ha v]; exact le_top

theorem vanishOne {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Finite H]
    {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] (f : H →ₜ* G)
    (kill : ∀ x : A,p • x=0) (cop : p.Coprime (Nat.card H)) :
    (localRestrictionOne (M:=A) f).ker = ⊤ := by
  letI := restrictAction A f
  letI : ContinuousSMul H A := ⟨(continuous_smul (M:=G) (X:=A)).comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  apply top_unique
  intro x _
  rw [AddMonoidHom.mem_ker]
  let z := localRestrictionOne (M:=A) f x
  have a := natCard_nsmul_H1_eq_zero (G:=H) z
  have b := nsmul_H1_eq_zero (G:=H) (n:=p) kill z
  have eq := Nat.dvd_gcd ((addOrderOf_dvd_iff_nsmul_eq_zero).mpr b) ((addOrderOf_dvd_iff_nsmul_eq_zero).mpr a)
  rw [cop] at eq
  simpa only [Nat.dvd_one.mp eq,one_nsmul] using addOrderOf_nsmul_eq_zero z

theorem archShaOne (par : archCoprime K p) (kill : ∀ x : M,p • x=0) :
    shaOne (selectedLoc e (↑V)) M = shaOne (finiteLoc e V) M := by
  refine infArch V (fun j => (localRestrictionOne (M:=M) (selectedLoc e (↑V) j)).ker) ?_
  intro v
  obtain ⟨fin,cop⟩ := archOrder par v
  haveI : Finite (AbsoluteGaloisGroup (placeField K (Sum.inr v))) := fin
  exact vanishOne (G:=GalS K V)
    (selectedLoc e (↑V) ⟨.inr v,trivial⟩) kill cop

theorem vanishTwo {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Finite H]
    {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] (f : H →ₜ* G)
    (kill : ∀ x : A,p • x=0) (cop : p.Coprime (Nat.card H)) :
    (localRestrictionTwo (M:=A) f).ker = ⊤ := by
  letI := restrictAction A f
  letI : ContinuousSMul H A := ⟨(continuous_smul (M:=G) (X:=A)).comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  apply top_unique
  intro x _
  rw [AddMonoidHom.mem_ker]
  let z := localRestrictionTwo (M:=A) f x
  have a := natCard_nsmul_H2_eq_zero (G:=H) z
  have b := nsmul_H2_eq_zero (G:=H) (n:=p) kill z
  have eq := Nat.dvd_gcd ((addOrderOf_dvd_iff_nsmul_eq_zero).mpr b) ((addOrderOf_dvd_iff_nsmul_eq_zero).mpr a)
  rw [cop] at eq
  simpa only [Nat.dvd_one.mp eq,one_nsmul] using addOrderOf_nsmul_eq_zero z

theorem archShaTwo (par : archCoprime K p) (kill : ∀ x : M,p • x=0) :
    shaTwo (selectedLoc e (↑V)) M = shaTwo (finiteLoc e V) M := by
  refine infArch V (fun j => (localRestrictionTwo (M:=M) (selectedLoc e (↑V) j)).ker) ?_
  intro v
  obtain ⟨fin,cop⟩ := archOrder par v
  haveI : Finite (AbsoluteGaloisGroup (placeField K (Sum.inr v))) := fin
  exact vanishTwo (G:=GalS K V)
    (selectedLoc e (↑V) ⟨.inr v,trivial⟩) kill cop
end
end PhaseThirteen
open GroundTheory.ProfCoh CategoryTheory TauCeti TauCeti.ContCohomology MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 300000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  (e : placeEmbeddings K) (V : Finset (Places K))
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
attribute [local instance] rootsAction
local notation "L₀" => TauCeti.RestrictedRamification.maxUnramifiedOutside K (SeparableClosure K) V
local notation "G₀" => GalS K V
local notation "D₀" => bundled G₀ (rootModule p L₀)
local notation "r₀" => selectedLoc e V


def idOnKernel {T : Type} [AddCommGroup T] {A B : AddSubgroup T} (h : A = B) : A ≃+ B where
  toFun x := ⟨x.val,by rw [← h];exact x.property⟩
  invFun x := ⟨x.val,by rw [h];exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {M W X Y : Type}
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (GalS K V) M] [ContinuousSMul (GalS K V) M]
  [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W] [DistribMulAction (GalS K V) W] [ContinuousSMul (GalS K V) W]
  [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X] [DistribMulAction (GalS K V) X] [ContinuousSMul (GalS K V) X]
  [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] [DistribMulAction (GalS K V) Y] [ContinuousSMul (GalS K V) Y]

theorem extendPair (par : archCoprime K p)
    (km : ∀ x : M,p • x = 0) (kw : ∀ x : W,p • x = 0)
    (kx : ∀ x : X,p • x = 0) (ky : ∀ x : Y,p • x = 0)
    (g : M →+[GalS K V] W) (f : Y →+[GalS K V] X)
    (pairs : ∃ (P : shaTwo (finiteLoc e V) M ≃+ (shaOne (finiteLoc e V) X →+ ZMod p))
      (Q : shaTwo (finiteLoc e V) W ≃+ (shaOne (finiteLoc e V) Y →+ ZMod p)),
      ∀ x y, Q (pushShaTwo (finiteLoc e V) g x) y = P x (pushShaOne (finiteLoc e V) f y)) :
    ∃ (P : shaTwo (selectedLoc e (↑V)) M ≃+ (shaOne (selectedLoc e (↑V)) X →+ ZMod p))
      (Q : shaTwo (selectedLoc e (↑V)) W ≃+ (shaOne (selectedLoc e (↑V)) Y →+ ZMod p)),
      ∀ x y, Q (pushShaTwo (selectedLoc e (↑V)) g x) y = P x (pushShaOne (selectedLoc e (↑V)) f y) := by
  let a := idOnKernel (archShaTwo e V M par km)
  let b := idOnKernel (archShaOne e V X par kx)
  let c := idOnKernel (archShaTwo e V W par kw)
  let d := idOnKernel (archShaOne e V Y par ky)
  obtain ⟨P,Q,adj⟩ := pairs
  exact ⟨(a.trans P).trans (changeFunctional b.symm p),
    (c.trans Q).trans (changeFunctional d.symm p), fun x y => adj (a x) (d y)⟩
end
end PhaseThirteen
#check @PhaseThirteen.archOrder
#print axioms PhaseThirteen.archOrder
#check @PhaseThirteen.finiteLoc
#print axioms PhaseThirteen.finiteLoc
#check @PhaseThirteen.archShaOne
#print axioms PhaseThirteen.archShaOne
#check @PhaseThirteen.archShaTwo
#print axioms PhaseThirteen.archShaTwo
#check @PhaseThirteen.extendPair
#print axioms PhaseThirteen.extendPair
