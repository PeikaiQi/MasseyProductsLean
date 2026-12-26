import Maps15
/- Adapted Tau Ceti InternalHom for Lean 4.33.1. -/
set_option linter.all false
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
namespace TauCeti

section Action

variable {G : Type*} [Group G] {M : Type*} [AddMonoid M] [DistribMulAction G M]
  {N : Type*} [AddMonoid N] [DistribMulAction G N]

/-- The conjugation action of `G` on the internal hom `M →+ N`, sending `φ` to
`m ↦ g • φ (g⁻¹ • m)`. This is the action making evaluation equivariant; see
`homAction_apply_smul`. -/
def homAction (g : G) (φ : M →+ N) : M →+ N :=
  (DistribSMul.toAddMonoidHom N g).comp (φ.comp (DistribSMul.toAddMonoidHom M g⁻¹))

@[simp]
theorem homAction_apply (g : G) (φ : M →+ N) (m : M) : homAction g φ m = g • φ (g⁻¹ • m) := (rfl)

@[simp]
theorem homAction_one (φ : M →+ N) : homAction (1 : G) φ = φ := by
  ext m
  simp

@[simp]
theorem homAction_mul (g h : G) (φ : M →+ N) :
    homAction (g * h) φ = homAction g (homAction h φ) := by
  ext m
  simp [mul_smul, mul_inv_rev]

@[simp]
theorem homAction_zero (g : G) : homAction g (0 : M →+ N) = 0 := by
  ext m
  simp

section AddCommMonoid

variable {N : Type*} [AddCommMonoid N] [DistribMulAction G N]

/-- The conjugation action is additive in the homomorphism. Of the four laws only `homAction_zero`
holds for a bare additive-monoid codomain; this one and `homAction_neg` and `homAction_sub` all
name the pointwise structure on `M →+ N`, hence need a commutative codomain. -/
@[simp]
theorem homAction_add (g : G) (φ ψ : M →+ N) :
    homAction g (φ + ψ) = homAction g φ + homAction g ψ := by
  ext m
  simp

end AddCommMonoid

section AddCommGroup

variable {N : Type*} [AddCommGroup N] [DistribMulAction G N]

/-- The conjugation action commutes with negation for an additive commutative codomain group. -/
@[simp]
theorem homAction_neg (g : G) (φ : M →+ N) : homAction g (-φ) = -homAction g φ := by
  ext m
  simp

/-- The conjugation action commutes with subtraction for an additive commutative codomain group. -/
@[simp]
theorem homAction_sub (g : G) (φ ψ : M →+ N) :
    homAction g (φ - ψ) = homAction g φ - homAction g ψ := by
  ext m
  simp [smul_sub]

end AddCommGroup

/-- Evaluation `(φ, m) ↦ φ m` is equivariant for the conjugation action on `M →+ N`. This is the
equivariance that makes the duality cup pairings well typed, and it is what fixes the direction of
the conjugation action. -/
theorem homAction_apply_smul (g : G) (φ : M →+ N) (m : M) : homAction g φ (g • m) = g • φ m := by
  simp

/-- A group element fixes `φ` for the conjugation action exactly when `φ` commutes with its
action. It is deliberately not `@[simp]`: `homAction g φ = φ` is the shape in which the openness
and compact-group statements below are phrased, and rewriting it away would take them out of
simp-normal form. -/
theorem homAction_eq_self_iff {g : G} {φ : M →+ N} :
    homAction g φ = φ ↔ ∀ m : M, φ (g • m) = g • φ m := by
  constructor
  · intro h m
    have hm := homAction_apply_smul g φ m
    rwa [h] at hm
  · intro h
    ext m
    rw [homAction_apply, ← h, smul_inv_smul]

/-- The fixed points of the conjugation action are exactly the `G`-equivariant homomorphisms. -/
theorem forall_homAction_eq_self_iff {φ : M →+ N} :
    (∀ g : G, homAction g φ = φ) ↔ ∀ (g : G) (m : M), φ (g • m) = g • φ m :=
  forall_congr' fun _ => homAction_eq_self_iff

@[simp]
theorem homAction_id (g : G) : homAction g (AddMonoidHom.id N) = AddMonoidHom.id N :=
  homAction_eq_self_iff.mpr fun _ => rfl

/-- The conjugation action is functorial for composition of homomorphisms. -/
theorem homAction_comp {P : Type*} [AddMonoid P] [DistribMulAction G P] (g : G) (φ : M →+ N)
    (ψ : N →+ P) : homAction g (ψ.comp φ) = (homAction g ψ).comp (homAction g φ) := by
  ext m
  simp

/-- At a group element acting trivially on the source, the conjugation action on `M →+ N` is
Mathlib's codomain-pointwise action. -/
theorem homAction_eq_smul_of_smul_eq_self {g : G} (h : ∀ m : M, g • m = m) (φ : M →+ N) :
    homAction g φ = g • φ := by
  ext m
  simp [inv_smul_eq_iff.mpr (h m).symm]

end Action

section Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
  {M : Type*} [AddMonoid M] [TopologicalSpace M] [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type*} [AddMonoid N] [TopologicalSpace N] [DistribMulAction G N] [ContinuousSMul G N]

/-- Each value of the conjugation action is continuous in the group variable, as soon as `φ`
itself is continuous. -/
theorem continuous_homAction_apply {φ : M →+ N} (hφ : Continuous φ) (m : M) :
    Continuous fun g : G => homAction g φ m := by
  simp only [homAction_apply]
  exact continuous_id.smul (hφ.comp (continuous_inv.smul continuous_const))

/-- The conjugation action is continuous into the ambient function space `M → N`, as soon as `φ`
itself is continuous. -/
theorem continuous_homAction_coe {φ : M →+ N} (hφ : Continuous φ) :
    Continuous fun g : G => ((homAction g φ : M →+ N) : M → N) :=
  continuous_pi fun m => continuous_homAction_apply hφ m

omit [ContinuousInv G] in
/-- For a finite `M` and a discrete `N` the set of group elements fixing a continuous `φ` is open,
without any continuity of inversion on `G`. As for the two continuity lemmas above, the source only
has to be discrete where `Continuous φ` is discharged. This is what the
`ContinuousSMul G (InternalHom G M N)` instance below rests on, through
`continuousSMul_iff_stabilizer_isOpen`. -/
theorem isOpen_setOfPred_homAction_eq_self [Finite M] [DiscreteTopology N] {φ : M →+ N}
    (hφ : Continuous φ) : IsOpen {g : G | homAction g φ = φ} := by
  -- By `homAction_eq_self_iff` the set is the finite intersection of the sets where the continuous
  -- maps `g ↦ φ (g • m)` and `g ↦ g • φ m` into the discrete `N` agree.
  have hset : {g : G | homAction g φ = φ} = ⋂ m : M, {g : G | φ (g • m) = g • φ m} := by
    ext g
    simp [homAction_eq_self_iff]
  rw [hset]
  refine isOpen_iInter_of_finite fun m ↦ ?_
  exact (isOpen_discrete {p : N × N | p.1 = p.2}).preimage
    ((hφ.comp (continuous_id.smul continuous_const)).prodMk (continuous_id.smul continuous_const))

end Topology

/-- The internal hom of two `G`-modules: the additive homomorphisms `M →+ N` carrying the
conjugation action `g • φ = homAction g φ`. It is a one-field wrapper around `M →+ N` rather than
`M →+ N` itself because Mathlib registers the codomain-pointwise action on the latter; this is the
type on which continuous cohomology of the internal hom is to be taken. The group `G` is a phantom
parameter, recording which action is meant. The type carries the discrete topology unconditionally,
and is the internal hom of *discrete* `G`-modules in the setting this file establishes: `M` finite
discrete and `N` discrete, which is sufficient for the action to be continuous. -/
@[ext]
structure InternalHom (G : Type*) (M : Type*) [AddMonoid M] (N : Type*) [AddMonoid N] where
  /-- Regard an additive homomorphism as an element of the internal hom. -/
  of (G) ::
  /-- Regard an element of the internal hom as an additive homomorphism, forgetting the action. -/
  toAddMonoidHom : M →+ N

namespace InternalHom

variable {G : Type*} {M : Type*} [AddMonoid M] {N : Type*} [AddMonoid N]

@[simp]
theorem of_toAddMonoidHom (φ : InternalHom G M N) : of G φ.toAddMonoidHom = φ := rfl

/-- The internal hom always carries the discrete topology, by definition; see the implementation
notes for when that is the intended topology. -/
instance : TopologicalSpace (InternalHom G M N) := ⊥

instance : DiscreteTopology (InternalHom G M N) := ⟨rfl⟩

/-- The internal hom of two finite modules is finite: an additive homomorphism is determined by its
underlying function. -/
instance [Finite M] [Finite N] : Finite (InternalHom G M N) :=
  Finite.of_injective (fun φ : InternalHom G M N => (φ.toAddMonoidHom : M → N))
    fun _ _ h => InternalHom.ext (DFunLike.coe_injective h)

/-- The internal hom out of a subsingleton module is a subsingleton: a homomorphism out of the zero
module is zero. -/
instance [Subsingleton M] : Subsingleton (InternalHom G M N) :=
  ⟨fun φ ψ => InternalHom.ext (AddMonoidHom.ext fun m => by
    rw [Subsingleton.elim m 0, map_zero, map_zero])⟩

section Additive

variable (G) {N : Type*} [AddCommMonoid N]

instance : AddCommMonoid (InternalHom G M N) :=
  fast_instance% (⟨toAddMonoidHom, of G, fun _ => rfl, fun _ => rfl⟩ :
    InternalHom G M N ≃ (M →+ N)).addCommMonoid

/-- The evaluation pairing out of the internal hom: the additive homomorphism that
forgets the action, so that `evalPairing G φ m` is the evaluation `φ m`. Its equivariance is
`evalPairing_equivariant`. -/
def evalPairing : InternalHom G M N →+ (M →+ N) where
  toFun := toAddMonoidHom
  map_zero' := rfl
  map_add' _ _ := rfl

variable {G}

@[simp]
theorem evalPairing_apply (φ : InternalHom G M N) : evalPairing G φ = φ.toAddMonoidHom := (rfl)

@[simp]
theorem toAddMonoidHom_zero : (0 : InternalHom G M N).toAddMonoidHom = 0 := rfl

@[simp]
theorem toAddMonoidHom_add (φ ψ : InternalHom G M N) :
    (φ + ψ).toAddMonoidHom = φ.toAddMonoidHom + ψ.toAddMonoidHom := rfl

@[simp]
theorem of_zero : of G (0 : M →+ N) = 0 := rfl

@[simp]
theorem of_add (φ ψ : M →+ N) : of G (φ + ψ) = of G φ + of G ψ := rfl

@[simp]
theorem toAddMonoidHom_nsmul (n : ℕ) (φ : InternalHom G M N) :
    (n • φ).toAddMonoidHom = n • φ.toAddMonoidHom := rfl

@[simp]
theorem of_nsmul (n : ℕ) (φ : M →+ N) : of G (n • φ) = n • of G φ := rfl

/-- A natural number killing the codomain kills the internal hom. -/
theorem nsmul_eq_zero {n : ℕ} (hN : ∀ x : N, n • x = 0) (φ : InternalHom G M N) : n • φ = 0 := by
  ext m
  simp [hN]

/-- A natural number killing the domain kills the internal hom. -/
theorem nsmul_eq_zero_of_domain {n : ℕ} (hM : ∀ x : M, n • x = 0) (φ : InternalHom G M N) :
    n • φ = 0 := by
  ext m
  simp [← map_nsmul, hM]

end Additive

section AddCommGroup

variable {N : Type*} [AddCommGroup N]

/-- For a codomain that is an additive commutative group, so is the internal hom; together with the
discrete topology below this supplies coefficients for continuous cohomology. -/
instance : AddCommGroup (InternalHom G M N) :=
  fast_instance% (⟨toAddMonoidHom, of G, fun _ => rfl, fun _ => rfl⟩ :
    InternalHom G M N ≃ (M →+ N)).addCommGroup

@[simp]
theorem toAddMonoidHom_neg (φ : InternalHom G M N) :
    (-φ).toAddMonoidHom = -φ.toAddMonoidHom := rfl

@[simp]
theorem toAddMonoidHom_sub (φ ψ : InternalHom G M N) :
    (φ - ψ).toAddMonoidHom = φ.toAddMonoidHom - ψ.toAddMonoidHom := rfl

@[simp]
theorem of_neg (φ : M →+ N) : of G (-φ) = -of G φ := rfl

@[simp]
theorem of_sub (φ ψ : M →+ N) : of G (φ - ψ) = of G φ - of G ψ := rfl

@[simp]
theorem toAddMonoidHom_zsmul (z : ℤ) (φ : InternalHom G M N) :
    (z • φ).toAddMonoidHom = z • φ.toAddMonoidHom := rfl

@[simp]
theorem of_zsmul (z : ℤ) (φ : M →+ N) : of G (z • φ) = z • of G φ := rfl

end AddCommGroup

section Action

variable [Group G] [DistribMulAction G M] [DistribMulAction G N]

/-- The conjugation action of `G` on the internal hom. -/
instance : SMul G (InternalHom G M N) where
  smul g φ := of G (homAction g φ.toAddMonoidHom)

@[simp]
theorem toAddMonoidHom_smul (g : G) (φ : InternalHom G M N) :
    (g • φ).toAddMonoidHom = homAction g φ.toAddMonoidHom := rfl

@[simp]
theorem smul_of (g : G) (φ : M →+ N) : g • of G φ = of G (homAction g φ) := rfl

instance : MulAction G (InternalHom G M N) where
  one_smul φ := by ext m; simp
  mul_smul g h φ := by ext m; simp [homAction_mul]

/-- A single group element fixes an element of the internal hom exactly when the underlying
homomorphism commutes with its action; this is `homAction_eq_self_iff` on the carrier, and the form
in which a stabilizer membership or an `exists_openNormalSubgroup_smul_eq_self` hypothesis is
consumed. Like `homAction_eq_self_iff` it is deliberately not `@[simp]`, since `g • φ = φ` is the
shape in which those statements are phrased. -/
theorem smul_eq_self_iff {g : G} {φ : InternalHom G M N} :
    g • φ = φ ↔ ∀ m : M, φ.toAddMonoidHom (g • m) = g • φ.toAddMonoidHom m := by
  rw [InternalHom.ext_iff, toAddMonoidHom_smul, homAction_eq_self_iff]

section SignAction

/-- If `g` acts by negation on `M` and trivially on `N`, and the only self-negative element
of `N` is zero, then `g` fixes an internal hom `φ` exactly when `φ = 0`. -/
theorem smul_eq_self_iff_eq_zero_of_smul_eq_neg {G M N : Type*} [Group G] [AddGroup M]
    [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N] {g : G}
    (hM : ∀ m : M, g • m = -m) (hN : ∀ n : N, g • n = n)
    (hN₂ : ∀ n : N, -n = n → n = 0) (φ : InternalHom G M N) :
    g • φ = φ ↔ φ = 0 := by
  rw [smul_eq_self_iff]
  constructor
  · intro h
    apply InternalHom.ext
    refine AddMonoidHom.ext fun m => ?_
    have hm : -φ.toAddMonoidHom m = φ.toAddMonoidHom m := by
      simpa only [hM m, map_neg, hN] using h m
    rw [toAddMonoidHom_zero, AddMonoidHom.zero_apply]
    exact hN₂ _ hm
  · rintro rfl m
    simp only [toAddMonoidHom_zero, AddMonoidHom.zero_apply, smul_zero]

end SignAction

/-- For trivial actions on `M` and `N`, the conjugation action on `InternalHom G M N` is
trivial. -/
theorem smul_eq_self_of_smul_eq_self (hM : ∀ (g : G) (m : M), g • m = m)
    (hN : ∀ (g : G) (x : N), g • x = x) (g : G) (φ : InternalHom G M N) : g • φ = φ :=
  smul_eq_self_iff.2 fun m => by rw [hM, hN]

/-- The fixed points of the internal hom are the `G`-equivariant homomorphisms. This is the
degree-zero invariants of the conjugation action, phrased through Mathlib's
`MulAction.fixedPoints`, which is the invariants object the surrounding development uses. It is
deliberately not `@[simp]`: Mathlib's `MulAction.mem_fixedPoints` already rewrites the left-hand
side, so a `simp` attribute here would be shadowed and the `simpNF` linter rejects it. -/
theorem mem_fixedPoints_iff {φ : InternalHom G M N} :
    φ ∈ MulAction.fixedPoints G (InternalHom G M N) ↔
      ∀ (g : G) (m : M), φ.toAddMonoidHom (g • m) = g • φ.toAddMonoidHom m := by
  simp only [MulAction.mem_fixedPoints]
  exact forall_congr' fun _ => smul_eq_self_iff

/-- For a finite discrete `M` and a discrete `N` over a topological group, the conjugation action
on the internal hom is continuous: this is the statement that `InternalHom G M N` is again a
discrete `G`-module. -/
instance [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul G M] [Finite M] [TopologicalSpace N] [DiscreteTopology N]
    [ContinuousSMul G N] : ContinuousSMul G (InternalHom G M N) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun φ => ?_
  have hset : (MulAction.stabilizer G φ : Set G)
      = {g : G | homAction g φ.toAddMonoidHom = φ.toAddMonoidHom} := by
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_ofPred_eq,
      smul_eq_self_iff, homAction_eq_self_iff]
  rw [hset]
  exact isOpen_setOfPred_homAction_eq_self continuous_of_discreteTopology

section Distrib

variable {N : Type*} [AddCommMonoid N] [DistribMulAction G N]

instance : DistribMulAction G (InternalHom G M N) :=
  { (inferInstance : MulAction G (InternalHom G M N)) with
    smul_zero := fun _ => by ext m; simp
    smul_add := fun _ _ _ => by ext m; simp }

/-- The evaluation pairing is `G`-equivariant: this is the carrier form of
`homAction_apply_smul`. -/
theorem evalPairing_equivariant (g : G) (φ : InternalHom G M N) (m : M) :
    evalPairing G (g • φ) (g • m) = g • evalPairing G φ m := by
  simp only [evalPairing_apply, toAddMonoidHom_smul]
  exact homAction_apply_smul g _ m

/-- The opposite evaluation pairing `(m, φ) ↦ φ m` is `G`-equivariant: `evalPairing_equivariant`
with its two arguments swapped, in the form a cup product along the opposite pairing takes. -/
theorem evalPairing_flip_equivariant (g : G) (m : M) (φ : InternalHom G M N) :
    (evalPairing G).flip (g • m) (g • φ) = g • (evalPairing G).flip m φ :=
  evalPairing_equivariant g φ m

end Distrib

end Action

end InternalHom

namespace InternalHom

/-! ### Contravariant functoriality in the source -/

section Precomp

variable (G : Type*) [Group G] {M M' : Type*} [AddMonoid M] [AddMonoid M'] [DistribMulAction G M]
  [DistribMulAction G M'] {N : Type*} [AddCommMonoid N] [DistribMulAction G N]

/-- Precomposition with an equivariant homomorphism `f : M →+[G] M'`, as an equivariant homomorphism
`InternalHom G M' N →+[G] InternalHom G M N`: the internal hom is contravariantly functorial in its
source. Its values are characterized by `evalPairing_precomp`. -/
def precomp (f : M →+[G] M') : InternalHom G M' N →+[G] InternalHom G M N where
  toFun φ := of G (φ.toAddMonoidHom.comp (f : M →+ M'))
  map_smul' g φ := by
    ext m
    simp [homAction_apply, map_smul]
  map_zero' := rfl
  map_add' _ _ := rfl

end Precomp
end InternalHom
end TauCeti
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000
variable {p : ℕ} [Fact p.Prime]
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩

variable {G : Type} [Group G] {M W : Type} [AddCommGroup M] [AddCommGroup W]
  [DistribMulAction G M] [DistribMulAction G W]

def evalMap (p : ℕ) [Fact p.Prime] (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M] :
    M →+[G] InternalHom G (InternalHom G M (ZMod p)) (ZMod p) where
  toFun m := InternalHom.of G (AddMonoidHom.mk' (fun f => f.toAddMonoidHom m) (by intros; rfl))
  map_zero' := by apply InternalHom.ext; ext f; exact f.toAddMonoidHom.map_zero
  map_add' x y := by apply InternalHom.ext; ext f; exact f.toAddMonoidHom.map_add x y
  map_smul' g x := by
    apply InternalHom.ext
    apply AddMonoidHom.ext
    intro f
    change f.toAddMonoidHom (g • x) = f.toAddMonoidHom (g⁻¹⁻¹ • x)
    rw [inv_inv]

def evalIso (p : ℕ) [Fact p.Prime] (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M]
    [Module (ZMod p) M] [Finite M] :
    M ≃+ InternalHom G (InternalHom G M (ZMod p)) (ZMod p) := by
  let i : Module.Dual (ZMod p) M →+ InternalHom G M (ZMod p) :=
    AddMonoidHom.mk' (fun f => InternalHom.of G f.toAddMonoidHom) (by intros; rfl)
  let e := Module.evalEquiv (ZMod p) M
  refine AddEquiv.ofBijective (evalMap p G M).toAddMonoidHom ⟨?_,?_⟩
  · intro x y h
    exact e.injective (LinearMap.ext fun f =>
      congrArg (fun t => InternalHom.toAddMonoidHom t (i f)) h)
  · intro f
    obtain ⟨x,hx⟩ := e.surjective (AddMonoidHom.toZModLinearMap p (f.toAddMonoidHom.comp i))
    exact ⟨x,InternalHom.ext (AddMonoidHom.ext fun t =>
      DFunLike.congr_fun hx (AddMonoidHom.toZModLinearMap p t.toAddMonoidHom))⟩

theorem evalNatural (f : M →+[G] W) (x : M) :
    InternalHom.precomp G (InternalHom.precomp G f (N:=ZMod p)) (evalMap p G M x) =
      evalMap p G W (f x) := rfl
end
end PhaseThirteen
open TauCeti TauCeti.RestrictedRamification MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 1500000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime]
attribute [local instance] rootsAction
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
variable {M W : Type} [AddCommGroup M] [AddCommGroup W]
    [DistribMulAction Gal(L/K) M] [DistribMulAction Gal(L/K) W]

def toCartier (h : hasRoots K p) (L M : Type) [Field L] [Algebra K L] [AddCommGroup M] :
    InternalHom Gal(L/K) M (ZMod p) ≃+ InternalHom Gal(L/K) M (rootModule p L) where
  toFun f := InternalHom.of _ ((rootCoordinates h L).toAddMonoidHom.comp f.toAddMonoidHom)
  invFun f := InternalHom.of _ ((rootCoordinates h L).symm.toAddMonoidHom.comp f.toAddMonoidHom)
  left_inv f := InternalHom.ext (AddMonoidHom.ext fun x => (rootCoordinates h L).symm_apply_apply _)
  right_inv f := InternalHom.ext (AddMonoidHom.ext fun x => (rootCoordinates h L).apply_symm_apply _)
  map_add' f g := InternalHom.ext (AddMonoidHom.ext fun x => (rootCoordinates h L).map_add _ _)

theorem cartierAction (h : hasRoots K p) (σ : Gal(L/K)) (f : InternalHom Gal(L/K) M (ZMod p)) :
    toCartier h L M (σ • f) = σ • toCartier h L M f := by
  apply InternalHom.ext
  apply AddMonoidHom.ext
  intro x
  exact congrArg Additive.ofMul (trivialOnBaseRoots h σ
    (rootCoordinates h L (f.toAddMonoidHom (σ⁻¹ • x))).toMul).symm

theorem cartierSquare (h : hasRoots K p) (f : M →+[Gal(L/K)] W)
    (y : InternalHom Gal(L/K) W (ZMod p)) :
    toCartier h L M (InternalHom.precomp _ f y) =
      InternalHom.precomp _ f (toCartier h L W y) := rfl
end
end PhaseThirteen
open GroundTheory.ProfCoh CategoryTheory TauCeti MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 1800000
variable {G M W N : Type} [Group G] [AddCommGroup M] [AddCommGroup W] [AddCommGroup N]
  [DistribMulAction G M] [DistribMulAction G W] [DistribMulAction G N]

def linearDualEquiv (G M N : Type) [Group G] [AddCommGroup M] [AddCommGroup N]
    [DistribMulAction G M] [DistribMulAction G N] :
    InternalHom G M N ≃+ (dualRep (bundled G N) (bundled G M)) where
  toFun f := (show M →ₗ[ULift.{0} ℤ] N from
    { toFun := f.toAddMonoidHom
      map_add' := f.toAddMonoidHom.map_add
      map_smul' := fun r x => map_zsmul f.toAddMonoidHom r.down x })
  invFun f := InternalHom.of _ (show M →ₗ[ULift.{0} ℤ] N from f).toAddMonoidHom
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem dualAction (g : G) (f : InternalHom G M N) :
    linearDualEquiv G M N (g • f) =
      (dualRep (bundled G N) (bundled G M)).ρ g (linearDualEquiv G M N f) := rfl

theorem dualArrow (f : M →+[G] W) (y : InternalHom G W N) :
    linearDualEquiv G M N (InternalHom.precomp G f y) =
      (dualMap (bundled G N) (bundledMap f)).hom (linearDualEquiv G W N y) := rfl

variable {K L : Type} [Field K] [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime]
  [DistribMulAction Gal(L/K) M] [DistribMulAction Gal(L/K) W]
attribute [local instance] rootsAction
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))

def cartierLinear (h : hasRoots K p) (L M : Type) [Field L] [Algebra K L] [AddCommGroup M]
    [DistribMulAction Gal(L/K) M] :
    InternalHom Gal(L/K) M (ZMod p) ≃+
    dualRep (bundled Gal(L/K) (rootModule p L)) (bundled Gal(L/K) M) :=
  (toCartier h L M).trans (linearDualEquiv _ _ _)

theorem cartierEquivariance (h : hasRoots K p) (σ : Gal(L/K)) (f : InternalHom Gal(L/K) M (ZMod p)) :
    cartierLinear h L M (σ • f) =
      (dualRep (bundled Gal(L/K) (rootModule p L)) (bundled Gal(L/K) M)).ρ σ (cartierLinear h L M f) :=
  (congrArg (linearDualEquiv Gal(L/K) M (rootModule p L)) (cartierAction h σ f)).trans
    (dualAction σ (toCartier h L M f))

theorem cartierProjection (h : hasRoots K p) (f : M →+[Gal(L/K)] W)
    (y : InternalHom Gal(L/K) W (ZMod p)) :
    cartierLinear h L M (InternalHom.precomp _ f y) =
      (dualMap (bundled Gal(L/K) (rootModule p L)) (bundledMap f)).hom
        (cartierLinear h L W y) := rfl
end
end PhaseThirteen

open TauCeti TauCeti.ContCohomology GroundTheory.ProfCoh MasseyResearch CategoryTheory
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime]
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
attribute [local instance] rootsAction
variable {M W : Type} [AddCommGroup M] [AddCommGroup W] [DistribMulAction Gal(L/K) M]
  [DistribMulAction Gal(L/K) W] [Module (ZMod p) M] [Finite M] [Module (ZMod p) W] [Finite W]

abbrev rootBidual (K L : Type) [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime]
    (M : Type) [AddCommGroup M] [DistribMulAction Gal(L/K) M] :=
  dualRep (bundled Gal(L/K) (rootModule p L))
    (bundled Gal(L/K) (InternalHom Gal(L/K) M (ZMod p)))

def rootEvaluation (h : hasRoots K p) (L M : Type) [Field L] [Algebra K L] [AddCommGroup M]
    [DistribMulAction Gal(L/K) M] [Module (ZMod p) M] [Finite M] : M ≃+ rootBidual K L p M :=
  (evalIso p Gal(L/K) M).trans (cartierLinear h L _)

theorem rootEvaluationAct (h : hasRoots K p) (g : Gal(L/K)) (x : M) :
    rootEvaluation h L M (g • x) = (rootBidual K L p M).ρ g (rootEvaluation h L M x) :=
  (congrArg (cartierLinear h L _) ((evalMap p Gal(L/K) M).map_smul g x)).trans
    (cartierEquivariance h g (evalMap p Gal(L/K) M x))

def rootIso (h : hasRoots K p) (L M : Type) [Field L] [Algebra K L] [AddCommGroup M]
    [DistribMulAction Gal(L/K) M] [Module (ZMod p) M] [Finite M] :
    bundled Gal(L/K) M ≅ rootBidual K L p M := by
  let e := rootEvaluation h L M
  have hf : ∀ (g : Gal(L/K)) (x : M), e (g • x) = (rootBidual K L p M).ρ g (e x) :=
    rootEvaluationAct h
  have hg (g : Gal(L/K)) (x : rootBidual K L p M) :
      e.symm ((rootBidual K L p M).ρ g x) = g • e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply,hf,e.apply_symm_apply]
  exact {
    hom := Rep.ofHom ⟨{ toFun := e
                        map_add' := e.map_add
                        map_smul' := fun r x => map_zsmul e r.down x },
      fun g => LinearMap.ext fun x => hf g x⟩
    inv := Rep.ofHom ⟨{ toFun := e.symm
                        map_add' := e.symm.map_add
                        map_smul' := fun r x => map_zsmul e.symm r.down x },
      fun g => LinearMap.ext fun x => hg g x⟩
    hom_inv_id := by ext x; exact e.symm_apply_apply x
    inv_hom_id := by ext x : 3; exact e.apply_symm_apply x }

theorem rootIsoSquare (h : hasRoots K p) (f : M →+[Gal(L/K)] W) :
    (rootIso h L M).hom ≫ dualMap (bundled Gal(L/K) (rootModule p L))
      (bundledMap (InternalHom.precomp Gal(L/K) f (N:=ZMod p))) =
    bundledMap f ≫ (rootIso h L W).hom := by
  ext : 2
  rfl

end
end PhaseThirteen
#check @PhaseThirteen.evalMap
#print axioms PhaseThirteen.evalMap
#check @PhaseThirteen.evalIso
#print axioms PhaseThirteen.evalIso
#check @PhaseThirteen.cartierLinear
#print axioms PhaseThirteen.cartierLinear
#check @PhaseThirteen.rootIso
#print axioms PhaseThirteen.rootIso
#check @PhaseThirteen.rootIsoSquare
#print axioms PhaseThirteen.rootIsoSquare
