import Orthogonality14
import ShaAdjoint
/- Adapted from Tau Ceti for Lean 4.33.1, low degree definitions and functoriality. -/
set_option linter.all false
set_option maxHeartbeats 1000000
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
namespace AddEquiv

section Symm

variable {G H M N : Type*} [Add M] [Add N] [SMul G M] [SMul H N]

/-- The inverse of an additive equivalence compatible with a change of the acting group is
compatible with a right inverse of that change: if `e (φ h • m) = h • e m` for a map `φ : H → G`
and `ψ : G → H` satisfies `φ (ψ g) = g`, then `e.symm (ψ g • n) = g • e.symm n`. For a
multiplicative equivalence `φ`, take `ψ = φ.symm` and `hφψ = φ.apply_symm_apply`. -/
theorem symm_map_smul_of_map_smul_of_rightInverse (e : M ≃+ N) (φ : H → G) (ψ : G → H)
    (hφψ : Function.RightInverse ψ φ) (hequiv : ∀ (h : H) (m : M), e (φ h • m) = h • e m)
    (g : G) (n : N) :
    e.symm (ψ g • n) = g • e.symm n := by
  simpa [hφψ g] using (congrArg e.symm (hequiv (ψ g) (e.symm n))).symm
end Symm
end AddEquiv

def ContinuousMulEquiv.toContinuousMonoidHom {A B : Type*} [Monoid A] [Monoid B]
    [TopologicalSpace A] [TopologicalSpace B] (f : A ≃ₜ* B) : A →ₜ* B :=
  ⟨f.toMulEquiv.toMonoidHom,f.continuous_toFun⟩
namespace TauCeti.ContCohomology

universe u v w

section Cochains

variable (G : Type u) [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]

/-- The continuous `1`-cochains: the additive subgroup of continuous elements of `G → M`.

Continuity is a predicate on a plain function rather than a bundled `C(G, M)`, matching the shape
of Mathlib's `groupCohomology.cocycles₁ : Submodule k (G → A)`. -/
def C1 : AddSubgroup (G → M) := continuousAddSubgroup G M

/-- The continuous `2`-cochains: the continuous `1`-cochains of the domain `G × G`. -/
def C2 : AddSubgroup (G × G → M) := C1 (G × G) M

variable {G M}

/-- Membership in `C¹` is continuity. -/
@[simp]
theorem mem_C1_iff {f : G → M} : f ∈ C1 G M ↔ Continuous f := (Iff.rfl)

/-- Membership in `C²` is continuity. -/
@[simp]
theorem mem_C2_iff {f : G × G → M} : f ∈ C2 G M ↔ Continuous f := mem_C1_iff

/-- The degree-`2` cochains are the degree-`1` cochains of `G × G`. This is how `C²` is defined,
but the definition is not exposed outside this file, so the identity is recorded as a theorem for
consumers that have to move between the two spellings. -/
theorem C2_eq_C1 : C2 G M = C1 (G × G) M := (rfl)

/-- Over a discrete group every `1`-cochain is continuous. -/
@[simp]
theorem C1_eq_top [DiscreteTopology G] : C1 G M = ⊤ :=
  (AddSubgroup.eq_top_iff' _).2 fun _ => mem_C1_iff.2 continuous_of_discreteTopology

/-- Over a discrete group every `2`-cochain is continuous: `G × G` is discrete too. -/
@[simp]
theorem C2_eq_top [DiscreteTopology G] : C2 G M = ⊤ := C1_eq_top (G := G × G) (M := M)

end Cochains

section Differentials

section Degree0

/-! Degree `0` needs nothing of `G` but a distributive scalar action. -/

variable (G : Type u) (M : Type v) [AddCommGroup M] [DistribSMul G M]

/-- The degree-`0` differential `(d⁰ m) g = g • m - m`. -/
def d0 : M →+ (G → M) where
  toFun m := fun g => g • m - m
  map_zero' := by ext g; simp
  map_add' m m' := by ext g; simp only [Pi.add_apply, smul_add]; abel

/-- The `1`-coboundaries `B¹ = range d⁰`, defined as an algebraic range. Under a continuous
action, `TauCeti.ContCohomology.B1_le_C1` shows that these cochains are continuous. -/
def B1 : AddSubgroup (G → M) := (d0 G M).range

/-- The image of `d⁰` is `B¹`. -/
theorem range_d0 : (d0 G M).range = B1 G M := (rfl)

variable {G M}

/-- The defining formula for `d⁰`. -/
@[simp]
theorem d0_apply (m : M) (g : G) : d0 G M m g = g • m - m := (rfl)

/-- An equivariant additive map commutes with the degree-`0` differential. -/
theorem map_d0_apply {N : Type w} [AddCommGroup N] [DistribSMul G N] (φ : M →+ N)
    (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) (m : M) (g : G) :
    φ (d0 G M m g) = d0 G N (φ m) g := by
  simp only [d0_apply, map_sub, hφ]

/-- Membership in `B¹` is Mathlib's unbundled `1`-coboundary condition. -/
@[simp]
theorem mem_B1_iff {f : G → M} : f ∈ B1 G M ↔ groupCohomology.IsCoboundary₁ f := by
  simp only [B1, AddMonoidHom.mem_range, groupCohomology.IsCoboundary₁, funext_iff, d0_apply]

/-- The introduction rule for `B¹`: every `d⁰`-image is a `1`-coboundary.

This is deliberately not `@[simp]`: `mem_B1_iff` already rewrites the left-hand side to
`groupCohomology.IsCoboundary₁ (d0 G M m)`. -/
theorem d0_mem_B1 (m : M) : d0 G M m ∈ B1 G M :=
  AddMonoidHom.mem_range.2 ⟨m, rfl⟩

section TrivialAction

variable (htriv : ∀ (g : G) (m : M), g • m = m)
include htriv

/-- For a trivial action `d⁰` vanishes. -/
theorem d0_eq_zero_of_smul_eq_self : d0 G M = 0 :=
  AddMonoidHom.ext fun m => funext fun g => by simp [htriv g m]

/-- For a trivial action there are no nonzero `1`-coboundaries. -/
theorem B1_eq_bot_of_smul_eq_self : B1 G M = ⊥ :=
  AddMonoidHom.range_eq_bot_iff.2 (d0_eq_zero_of_smul_eq_self htriv)

end TrivialAction

end Degree0

section CocycleConditions

/-! The higher differentials and the cocycle conditions they cut out need a multiplication on `G`
and no more, which is the level at which Mathlib states `groupCohomology.IsCocycle₁` and
`IsCocycle₂`. -/

variable (G : Type u) [Mul G] (M : Type v) [AddCommGroup M] [DistribSMul G M]

/-- The degree-`1` differential `(d¹ f) (g, h) = g • f h - f (g * h) + f g`. -/
def d1 : (G → M) →+ (G × G → M) where
  toFun f := fun q => q.1 • f q.2 - f (q.1 * q.2) + f q.1
  map_zero' := by ext q; simp
  map_add' f f' := by ext q; simp only [Pi.add_apply, smul_add]; abel

/-- The degree-`2` differential
`(d² f) (g, h, j) = g • f (h, j) - f (g * h, j) + f (g, h * j) - f (g, h)`. -/
def d2 : (G × G → M) →+ (G × G × G → M) where
  toFun f := fun q => q.1 • f (q.2.1, q.2.2) - f (q.1 * q.2.1, q.2.2) + f (q.1, q.2.1 * q.2.2)
    - f (q.1, q.2.1)
  map_zero' := by ext q; simp
  map_add' f f' := by ext q; simp only [Pi.add_apply, smul_add]; abel

variable {G M}

/-- The defining formula for `d¹`. -/
@[simp]
theorem d1_apply (f : G → M) (g h : G) : d1 G M f (g, h) = g • f h - f (g * h) + f g := (rfl)

/-- An equivariant additive map commutes with the degree-`1` differential. -/
theorem map_d1_apply {N : Type w} [AddCommGroup N] [DistribSMul G N] (φ : M →+ N)
    (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) (f : G → M) (g h : G) :
    φ (d1 G M f (g, h)) = d1 G N (fun x => φ (f x)) (g, h) := by
  simp only [d1_apply, map_add, map_sub, hφ]

/-- The defining formula for `d²`. -/
@[simp]
theorem d2_apply (f : G × G → M) (g h j : G) :
    d2 G M f (g, h, j) = g • f (h, j) - f (g * h, j) + f (g, h * j) - f (g, h) := (rfl)

/-- A `1`-cochain is killed by `d¹` exactly when it is a `1`-cocycle. Together with Mathlib's
`AddMonoidHom.mem_ker` this is the description of `ker d¹` that `Z¹` is built from. -/
@[simp]
theorem d1_apply_eq_zero_iff {f : G → M} :
    d1 G M f = 0 ↔ groupCohomology.IsCocycle₁ f := by
  simp only [funext_iff, Prod.forall, groupCohomology.IsCocycle₁, d1_apply, Pi.zero_apply]
  exact forall₂_congr fun g h => by rw [sub_add_eq_add_sub, sub_eq_zero, eq_comm]

/-- A `2`-cochain is killed by `d²` exactly when it is a `2`-cocycle. -/
@[simp]
theorem d2_apply_eq_zero_iff {f : G × G → M} :
    d2 G M f = 0 ↔ groupCohomology.IsCocycle₂ f := by
  simp only [funext_iff, Prod.forall, groupCohomology.IsCocycle₂, d2_apply, Pi.zero_apply]
  refine forall₃_congr fun g h j => ?_
  rw [← sub_eq_zero (a := f (g * h, j) + f (g, h)), ← neg_eq_zero]
  exact Eq.congr_left (by abel)

end CocycleConditions

section ComplexDegreeZero

/-! `d¹ ∘ d⁰ = 0` needs only an associative scalar action, without a unit or associativity
of the multiplication on `G`. -/

variable (G : Type u) [Mul G] (M : Type v) [AddCommGroup M] [DistribSMul G M]
  [IsScalarTower G G M]

/-- `d¹ ∘ d⁰ = 0`. -/
theorem d1_comp_d0 : (d1 G M).comp (d0 G M) = 0 := by
  refine AddMonoidHom.ext fun m => funext fun q => ?_
  obtain ⟨g, h⟩ := q
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, d1_apply, d0_apply,
    AddMonoidHom.zero_apply, Pi.zero_apply, smul_sub, ← smul_assoc, smul_eq_mul]
  abel

variable {G M}

/-- `d¹ ∘ d⁰ = 0`, evaluated at a `0`-cochain. -/
@[simp]
theorem d1_comp_d0_apply (m : M) : d1 G M (d0 G M m) = 0 :=
  DFunLike.congr_fun (d1_comp_d0 G M) m

end ComplexDegreeZero

section ComplexDegreeOne

/-! `d² ∘ d¹ = 0` additionally needs associativity of the multiplication on `G`. -/

variable (G : Type u) [Semigroup G] (M : Type v) [AddCommGroup M] [DistribSMul G M]
  [IsScalarTower G G M]

/-- `d² ∘ d¹ = 0`. -/
theorem d2_comp_d1 : (d2 G M).comp (d1 G M) = 0 := by
  refine AddMonoidHom.ext fun f => funext fun q => ?_
  obtain ⟨g, h, j⟩ := q
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, d2_apply, d1_apply,
    AddMonoidHom.zero_apply, Pi.zero_apply, smul_sub, smul_add, ← smul_assoc, smul_eq_mul,
    mul_assoc]
  abel

variable {G M}

/-- `d² ∘ d¹ = 0`, evaluated at a `1`-cochain. -/
@[simp]
theorem d2_comp_d1_apply (f : G → M) : d2 G M (d1 G M f) = 0 :=
  DFunLike.congr_fun (d2_comp_d1 G M) f

end ComplexDegreeOne
end Differentials
section Cocycles

variable (G : Type u) [Mul G] [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribSMul G M]

/-- The continuous `1`-cocycles `Z¹ = C¹ ⊓ ker d¹`; the closure of the cocycle condition under
the group operations is the one `AddMonoidHom.ker` already carries.
`TauCeti.ContCohomology.mem_Z1_iff` restates membership with the kernel spelled by Mathlib's
`groupCohomology.IsCocycle₁`. -/
def Z1 : AddSubgroup (G → M) := C1 G M ⊓ (d1 G M).ker

/-- The continuous `2`-cocycles `Z² = C² ⊓ ker d²`. -/
def Z2 : AddSubgroup (G × G → M) := C2 G M ⊓ (d2 G M).ker

/-- The `2`-coboundaries `B² = d¹(C¹)`, the image of the **continuous** `1`-cochains. The
restriction to `C¹` is what the complex asks for: `B²` has to be the image of the cochains the
complex is built from for `Z²/B²` to be the cohomology of the *continuous* complex, whereas the
image of all of `G → M` is the coboundaries of the abstract complex. -/
def B2 : AddSubgroup (G × G → M) := AddSubgroup.map (d1 G M) (C1 G M)

variable {G M}

/-- A cochain is a continuous `1`-cocycle exactly when it is continuous and satisfies the
`1`-cocycle identity. -/
@[simp]
theorem mem_Z1_iff {f : G → M} :
    f ∈ Z1 G M ↔ Continuous f ∧ groupCohomology.IsCocycle₁ f :=
  AddSubgroup.mem_inf.trans
    (and_congr mem_C1_iff (AddMonoidHom.mem_ker.trans d1_apply_eq_zero_iff))

/-- A cochain is a continuous `2`-cocycle exactly when it is continuous and satisfies the
`2`-cocycle identity. -/
@[simp]
theorem mem_Z2_iff {f : G × G → M} :
    f ∈ Z2 G M ↔ Continuous f ∧ groupCohomology.IsCocycle₂ f :=
  AddSubgroup.mem_inf.trans
    (and_congr mem_C2_iff (AddMonoidHom.mem_ker.trans d2_apply_eq_zero_iff))

/-- Membership in `B²` exhibits a *continuous* primitive. -/
@[simp]
theorem mem_B2_iff {f : G × G → M} :
    f ∈ B2 G M ↔ ∃ c : G → M, Continuous c ∧ d1 G M c = f := by
  simp only [B2, AddSubgroup.mem_map, mem_C1_iff]

/-- Membership in `B²`, with the primitive spelled out pointwise as in Mathlib's unbundled
`2`-coboundary condition. This is the degree-`2` counterpart of
`TauCeti.ContCohomology.mem_B1_iff`, which can be stated with `groupCohomology.IsCoboundary₁`
itself because `B¹` carries no continuity restriction on the primitive. -/
theorem mem_B2_iff' {f : G × G → M} :
    f ∈ B2 G M ↔ ∃ c : G → M, Continuous c ∧ ∀ g h : G, g • c h - c (g * h) + c g = f (g, h) := by
  simp only [mem_B2_iff, funext_iff, Prod.forall, d1_apply]

variable (G M)

/-- Continuous `1`-cocycles are continuous `1`-cochains. -/
theorem Z1_le_C1 : Z1 G M ≤ C1 G M := inf_le_left

/-- Continuous `2`-cocycles are continuous `2`-cochains. -/
theorem Z2_le_C2 : Z2 G M ≤ C2 G M := inf_le_left

end Cocycles
section Continuity

variable {G : Type u} [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DistribSMul G M] [ContinuousSMul G M]

/-- Every `1`-coboundary is continuous. -/
theorem continuous_d0_apply [ContinuousSub M] (m : M) : Continuous (d0 G M m) :=
  (continuous_id.smul continuous_const).sub continuous_const

variable [IsTopologicalAddGroup M] (G M)

/-- `1`-coboundaries are continuous `1`-cochains. -/
theorem B1_le_C1 : B1 G M ≤ C1 G M := by
  intro f hf
  obtain ⟨m, rfl⟩ := AddMonoidHom.mem_range.1 hf
  exact continuous_d0_apply m

end Continuity

section ContinuityMul

/-! `d¹` preserves continuity already at the level at which `d¹` itself is defined: a
multiplication on `G` and a distributive scalar action, with no unit and no associativity. -/

variable {G : Type u} [Mul G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DistribSMul G M] [ContinuousSMul G M]

/-- `d¹` preserves continuity. -/
theorem continuous_d1_apply [ContinuousSub M] {f : G → M} (hf : Continuous f) :
    Continuous (d1 G M f) :=
  have : ContinuousAdd M := ⟨by
    have h : Continuous fun p : M × M => p.1 - (0 - p.2) :=
      continuous_fst.sub (continuous_const.sub continuous_snd)
    simpa using h⟩
  ((continuous_fst.smul (hf.comp continuous_snd)).sub
    (hf.comp (continuous_fst.mul continuous_snd))).add (hf.comp continuous_fst)

variable [IsTopologicalAddGroup M] (G M)

/-- `2`-coboundaries are continuous `2`-cochains. -/
theorem B2_le_C2 : B2 G M ≤ C2 G M := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := mem_B2_iff.1 hf
  exact continuous_d1_apply hc

end ContinuityMul

section ContinuityAction

variable (G : Type u) [Mul G] [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribSMul G M] [IsScalarTower G G M] [ContinuousSMul G M]

/-- `d ∘ d = 0` in the form the degree-`1` quotient needs. -/
theorem B1_le_Z1 : B1 G M ≤ Z1 G M := by
  intro f hf
  obtain ⟨m, rfl⟩ := AddMonoidHom.mem_range.1 hf
  exact mem_Z1_iff.2 ⟨continuous_d0_apply m, d1_apply_eq_zero_iff.1 (d1_comp_d0_apply m)⟩

end ContinuityAction

section ContinuityMulAction

variable (G : Type u) [Semigroup G] [TopologicalSpace G] [ContinuousMul G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribSMul G M] [IsScalarTower G G M] [ContinuousSMul G M]

/-- `d ∘ d = 0` in the form the degree-`2` quotient needs. -/
theorem B2_le_Z2 : B2 G M ≤ Z2 G M := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := mem_B2_iff.1 hf
  exact mem_Z2_iff.2 ⟨continuous_d1_apply hc, d2_apply_eq_zero_iff.1 (d2_comp_d1_apply c)⟩

end ContinuityMulAction
section CohomologyDegree1

/-! Degree `1` of the cohomology is formed for a continuous unital monoid action. The inclusion
`TauCeti.ContCohomology.B1_le_Z1` ensures that the quotient is by all of `B¹`. -/

variable (G : Type u) [Monoid G] [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [hcont : ContinuousSMul G M]

/-- The first continuous cohomology group `H¹(G, M) = Z¹/B¹`.

The denominator is `B¹` viewed inside `Z¹`, in Mathlib's `AddSubgroup.addSubgroupOf` spelling,
so that no proof term enters the quotient subgroup. The hypotheses in force imply
`TauCeti.ContCohomology.B1_le_Z1`, so the subgroup divided out really is the whole of `B¹`:
`AddSubgroup.map_addSubgroupOf_eq_of_le (B1_le_Z1 G M)` says its image in `G → M` is `B¹` itself.

`H¹` is used as a bare additive group. It does inherit a quotient topology from the *pointwise*
topology on `G → M`, and that topology is not the intended one: it need not be discrete. For
trivial `ZMod 2` coefficients on a product of infinitely many copies of `C₂`, no finite set of
evaluations isolates the zero character. The comparison with canonical continuous cohomology is
therefore stated against `DiscreteH1`. -/
abbrev H1 :=
  let _h := B1_le_Z1 G M
  (Z1 G M) ⧸ ((B1 G M).addSubgroupOf (Z1 G M))

/-- The class map in degree `1`. -/
abbrev H1pi : (Z1 G M) →+ H1 G M := QuotientAddGroup.mk' _
variable {G M}

omit hcont in
/-- A continuous `1`-cocycle has trivial class exactly when it is a coboundary. -/
theorem H1pi_eq_zero_iff {f : Z1 G M} :
    (f : H1 G M) = 0 ↔ (f : G → M) ∈ B1 G M := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

omit hcont in
/-- Two continuous `1`-cocycles have the same class exactly when they differ by a coboundary. -/
@[simp]
theorem H1pi_eq_iff {f f' : Z1 G M} :
    (f : H1 G M) = (f' : H1 G M) ↔ (f : G → M) - f' ∈ B1 G M := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub]

/-- The kernel of the class map in degree `1` is the group of `1`-coboundaries. -/
theorem ker_H1pi : (H1pi G M).ker = (B1 G M).addSubgroupOf (Z1 G M) :=
  QuotientAddGroup.ker_mk' _

/-- **`H¹` inherits the exponent of its coefficients.** If `n` kills the coefficient module `M`,
then it kills every class in `H¹(G, M)`. -/
theorem nsmul_H1_eq_zero {n : ℕ} (h : ∀ m : M, n • m = 0) (x : H1 G M) : n • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    have hc : n • c = 0 := Subtype.ext (funext fun _ ↦ by simp [h])
    rw [← QuotientAddGroup.mk_nsmul, hc, QuotientAddGroup.mk_zero]

end CohomologyDegree1

section CohomologyDegree2

/-! Degree `2` needs a continuous multiplication on `G` besides, this being what makes `d¹`
preserve continuity and hence what
`TauCeti.ContCohomology.B2_le_Z2` — the inclusion the quotient below divides by — asks for. -/

variable (G : Type u) [Monoid G] [TopologicalSpace G] [hcontMul : ContinuousMul G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [hcontSmul : ContinuousSMul G M]

/-- The second continuous cohomology group `H²(G, M) = Z²/B²`.

As for `H¹` the denominator is `B²` viewed inside `Z²`, and the hypotheses in force imply
`TauCeti.ContCohomology.B2_le_Z2`, so the subgroup divided out really is the whole of `B²`. The
inherited quotient topology is again not the intended one, and `H²` is used as a bare additive
group. -/
abbrev H2 :=
  let _h := B2_le_Z2 G M
  (Z2 G M) ⧸ ((B2 G M).addSubgroupOf (Z2 G M))

/-- The class map in degree `2`. -/
abbrev H2pi : (Z2 G M) →+ H2 G M := QuotientAddGroup.mk' _
variable {G M}

omit hcontMul hcontSmul in
/-- A continuous `2`-cocycle has trivial class exactly when it is a coboundary. -/
theorem H2pi_eq_zero_iff {f : Z2 G M} :
    (f : H2 G M) = 0 ↔ (f : G × G → M) ∈ B2 G M := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

omit hcontMul hcontSmul in
/-- Two continuous `2`-cocycles have the same class exactly when they differ by a coboundary. -/
@[simp]
theorem H2pi_eq_iff {f f' : Z2 G M} :
    (f : H2 G M) = (f' : H2 G M) ↔ (f : G × G → M) - f' ∈ B2 G M := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub]

/-- **`H²` inherits the exponent of its coefficients.** If `n` kills the coefficient module `M`,
then it kills every class in `H²(G, M)`. -/
theorem nsmul_H2_eq_zero {n : ℕ} (h : ∀ m : M, n • m = 0) (x : H2 G M) : n • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    have hc : n • c = 0 := Subtype.ext (funext fun _ ↦ by simp [h])
    rw [← QuotientAddGroup.mk_nsmul, hc, QuotientAddGroup.mk_zero]

end CohomologyDegree2

section GroupExponent

variable {G : Type u} [Group G] [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **`H¹(G, M)` is killed by `Nat.card G`.** When `G` is finite, summing the `1`-cocycle identity
over `G` exhibits `Nat.card G • f` as a `1`-coboundary; when `G` is infinite, `Nat.card G = 0`. -/
theorem natCard_nsmul_H1_eq_zero (x : H1 G M) : Nat.card G • x = 0 := by
  cases finite_or_infinite G with
  | inl _ =>
    cases nonempty_fintype G
    induction x using QuotientAddGroup.induction_on with
    | _ f =>
      rw [← QuotientAddGroup.mk_nsmul, H1pi_eq_zero_iff, mem_B1_iff]
      refine ⟨-∑ h : G, (f : G → M) h, fun g ↦ ?_⟩
      have hf := (mem_Z1_iff.mp f.property).2
      have hshift : (∑ h : G, (f : G → M) (g * h)) = ∑ h : G, (f : G → M) h :=
        Fintype.sum_bijective _ (Group.mulLeft_bijective g) _ _ fun _ ↦ rfl
      have hsum : (∑ h : G, (f : G → M) (g * h)) =
          g • (∑ h : G, (f : G → M) h) + Nat.card G • (f : G → M) g := by
        simp [hf g, Finset.sum_add_distrib, Finset.smul_sum, Nat.card_eq_fintype_card]
      have heq := hshift.symm.trans hsum
      rw [smul_neg, sub_neg_eq_add, AddSubgroup.coe_nsmul, Pi.smul_apply]
      nth_rw 2 [heq]
      abel
  | inr _ => rw [Nat.card_eq_zero_of_infinite, zero_nsmul]

/-- **`H²(G, M)` is killed by `Nat.card G`.** When `G` is finite, summing the `2`-cocycle identity
over its third argument exhibits `Nat.card G • f` as the `2`-coboundary of a continuous `1`-cochain;
when `G` is infinite, `Nat.card G = 0`. -/
theorem natCard_nsmul_H2_eq_zero [ContinuousMul G] (x : H2 G M) : Nat.card G • x = 0 := by
  cases finite_or_infinite G with
  | inl _ =>
    cases nonempty_fintype G
    induction x using QuotientAddGroup.induction_on with
    | _ f =>
      rw [← QuotientAddGroup.mk_nsmul, H2pi_eq_zero_iff, mem_B2_iff']
      refine ⟨∑ k : G, fun u ↦ (f : G × G → M) (u, k), mem_C1_iff.mp <|
        sum_mem (t := (Finset.univ : Finset G)) fun k _ ↦
          mem_C1_iff.mpr ((mem_Z2_iff.mp f.property).1.comp (Continuous.prodMk_left k)),
              fun g h ↦ ?_⟩
      have hshift : (∑ k : G, (f : G × G → M) (g, h * k)) = ∑ k : G, (f : G × G → M) (g, k) :=
        Fintype.sum_bijective _ (Group.mulLeft_bijective h) _ _ fun _ ↦ rfl
      have hsum : (∑ k : G, (f : G × G → M) (g * h, k)) + Nat.card G • (f : G × G → M) (g, h) =
          g • (∑ k : G, (f : G × G → M) (h, k)) + ∑ k : G, (f : G × G → M) (g, h * k) := by
        simpa [Finset.sum_add_distrib, Finset.smul_sum, Nat.card_eq_fintype_card] using
          Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ ↦ (mem_Z2_iff.mp f.property).2 g h k
      rw [hshift, add_comm] at hsum
      simp only [Finset.sum_apply, AddSubgroup.coe_nsmul, Pi.smul_apply,
        eq_sub_iff_add_eq.mpr hsum]
      abel
  | inr _ => rw [Nat.card_eq_zero_of_infinite, zero_nsmul]

end GroupExponent
end TauCeti.ContCohomology
namespace TauCeti.ContCohomology

universe uG uH uM uN uK uP

section Cochains

variable {G : Type uG} {H : Type uH} {M : Type uM} {N : Type uN}
  [Monoid G] [Monoid H] [AddMonoid M] [AddMonoid N]

/-- Pullback of degree-one cochains along a monoid map and a coefficient map. -/
def cochainsMap1 (φ : H →* G) (f : M →+ N) : (G → M) →+ (H → N) where
  toFun c h := f (c (φ h))
  map_zero' := by
    ext h
    simp
  map_add' c d := by
    ext h
    simp

/-- Pullback of degree-two cochains along a monoid map and a coefficient map: the degree-one
pullback along the pair `φ × φ` of the domain. -/
def cochainsMap2 (φ : H →* G) (f : M →+ N) : (G × G → M) →+ (H × H → N) :=
  cochainsMap1 (φ.prodMap φ) f

/-- The defining formula for the degree-one cochain pullback. -/
@[simp]
theorem cochainsMap1_apply (φ : H →* G) (f : M →+ N) (c : G → M) (h : H) :
    cochainsMap1 φ f c h = f (c (φ h)) :=
  by rfl

/-- The defining formula for the degree-two cochain pullback. -/
@[simp]
theorem cochainsMap2_apply (φ : H →* G) (f : M →+ N) (c : G × G → M) (h k : H) :
    cochainsMap2 φ f c (h, k) = f (c (φ h, φ k)) :=
  by rfl

/-- Pullback of degree-one cochains is injective when the group map is surjective and the
coefficient map is injective. -/
theorem cochainsMap1_injective (φ : H →* G) (f : M →+ N) (hφ : Function.Surjective φ)
    (hf : Function.Injective f) : Function.Injective (cochainsMap1 φ f) :=
  hφ.injective_comp_right.comp hf.comp_left

/-- Pullback of degree-two cochains is injective when the group map is surjective and the
coefficient map is injective. -/
theorem cochainsMap2_injective (φ : H →* G) (f : M →+ N) (hφ : Function.Surjective φ)
    (hf : Function.Injective f) : Function.Injective (cochainsMap2 φ f) :=
  cochainsMap1_injective (φ.prodMap φ) f (hφ.prodMap hφ) hf

/-- Pullback preserves continuity of degree-one cochains. -/
theorem continuous_cochainsMap1 [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace M] [TopologicalSpace N] (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    {c : G → M} (hc : Continuous c) : Continuous (cochainsMap1 (φ : H →* G) f c) :=
  hf.comp (hc.comp φ.continuous)

/-- Pullback preserves continuity of degree-two cochains. -/
theorem continuous_cochainsMap2 [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace M] [TopologicalSpace N] (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    {c : G × G → M} (hc : Continuous c) : Continuous (cochainsMap2 (φ : H →* G) f c) :=
  continuous_cochainsMap1 (φ.prodMap φ) f hf hc

/-- Pullback of degree-one cochains along the identity compatible pair is the identity. -/
@[simp]
theorem cochainsMap1_id :
    cochainsMap1 (MonoidHom.id G) (AddMonoidHom.id M) =
      AddMonoidHom.id (G → M) := by
  ext c g
  rfl

/-- Pullback of degree-two cochains along the identity compatible pair is the identity. -/
@[simp]
theorem cochainsMap2_id :
    cochainsMap2 (MonoidHom.id G) (AddMonoidHom.id M) =
      AddMonoidHom.id (G × G → M) :=
  cochainsMap1_id

/-- Pullback of degree-one cochains along a composite compatible pair is the composite of the
pullbacks: it is contravariant in the group homomorphism and covariant in the coefficient map. -/
@[simp]
theorem cochainsMap1_comp {K : Type uK} {P : Type uP} [Monoid K] [AddMonoid P]
    (φ : H →* G) (ψ : K →* H) (f : M →+ N) (q : N →+ P) :
    cochainsMap1 (φ.comp ψ) (q.comp f) = (cochainsMap1 ψ q).comp (cochainsMap1 φ f) := by
  ext c k
  rfl

/-- Pullback of degree-two cochains along a composite compatible pair is the composite of the
pullbacks: it is contravariant in the group homomorphism and covariant in the coefficient map. -/
@[simp]
theorem cochainsMap2_comp {K : Type uK} {P : Type uP} [Monoid K] [AddMonoid P]
    (φ : H →* G) (ψ : K →* H) (f : M →+ N) (q : N →+ P) :
    cochainsMap2 (φ.comp ψ) (q.comp f) = (cochainsMap2 ψ q).comp (cochainsMap2 φ f) :=
  cochainsMap1_comp (φ.prodMap φ) (ψ.prodMap ψ) f q

end Cochains

section Naturality

/-! The naturality squares are where the differentials enter, so this is the first point at which
the coefficients have to be commutative groups carrying a distributive scalar action. Commutativity
is necessary because `d0`, `d1` and `d2` are additive homomorphisms; their formulas are not
additive for a general noncommutative additive group. -/

variable {G : Type uG} {H : Type uH} {M : Type uM} {N : Type uN}
  [Monoid G] [Monoid H] [AddCommGroup M] [AddCommGroup N]
  [DistribSMul G M] [DistribSMul H N]

/-- The degree-zero differential is natural in compatible pairs. -/
theorem cochainsMap1_d0 (φ : H →* G) (f : M →+ N)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (m : M) :
    cochainsMap1 φ f (d0 G M m) = d0 H N (f m) := by
  ext h
  simp only [cochainsMap1_apply, d0_apply, map_sub, hequiv]

/-- The degree-one differential is natural in compatible pairs. -/
theorem cochainsMap2_d1 (φ : H →* G) (f : M →+ N)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (c : G → M) :
    cochainsMap2 φ f (d1 G M c) = d1 H N (cochainsMap1 φ f c) := by
  ext p
  obtain ⟨h, k⟩ := p
  simp only [cochainsMap2_apply, d1_apply, map_add, map_sub, hequiv, cochainsMap1_apply,
    map_mul]

/-- The degree-two differential is natural in compatible pairs, evaluated at a point. -/
theorem d2_cochainsMap2_apply (φ : H →* G) (f : M →+ N)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (c : G × G → M) (h k j : H) :
    d2 H N (cochainsMap2 φ f c) (h, k, j) = f (d2 G M c (φ h, φ k, φ j)) := by
  simp only [d2_apply, cochainsMap2_apply, map_add, map_sub, hequiv, map_mul]

/-- A compatible pair sends degree-one coboundaries to degree-one coboundaries. -/
theorem cochainsMap1_mem_B1 (φ : H →* G) (f : M →+ N)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    {c : G → M} (hc : c ∈ B1 G M) :
    cochainsMap1 φ f c ∈ B1 H N := by
  obtain ⟨m, hm⟩ := mem_B1_iff.1 hc
  refine mem_B1_iff.2 ⟨f m, fun h => ?_⟩
  rw [cochainsMap1_apply, ← hm (φ h), map_sub, hequiv]

/-- A compatible pair sends degree-two coboundaries (coboundaries of continuous degree-one cochains)
to degree-two coboundaries. -/
theorem cochainsMap2_mem_B2 [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace M] [TopologicalSpace N] [IsTopologicalAddGroup M]
    [IsTopologicalAddGroup N] (φ : H →ₜ* G) (f : M →+ N)
    (hf : Continuous f) (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    {c : G × G → M} (hc : c ∈ B2 G M) :
    cochainsMap2 (φ : H →* G) f c ∈ B2 H N := by
  obtain ⟨b, hb, rfl⟩ := mem_B2_iff.1 hc
  refine mem_B2_iff.2 ⟨cochainsMap1 (φ : H →* G) f b,
    continuous_cochainsMap1 φ f hf hb, ?_⟩
  exact (cochainsMap2_d1 (φ : H →* G) f hequiv b).symm

end Naturality

section Cocycles

variable (G : Type uG) [Monoid G] [TopologicalSpace G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribSMul G M]
  (H : Type uH) [Monoid H] [TopologicalSpace H]
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribSMul H N]

/-- A compatible pair sends continuous degree-one cocycles to continuous degree-one cocycles. -/
theorem cochainsMap1_mem_Z1 (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) {c : G → M} (hc : c ∈ Z1 G M) :
    cochainsMap1 (φ : H →* G) f c ∈ Z1 H N := by
  refine mem_Z1_iff.2 ⟨continuous_cochainsMap1 φ f hf (mem_Z1_iff.1 hc).1,
    d1_apply_eq_zero_iff.1 ?_⟩
  rw [← cochainsMap2_d1 (φ : H →* G) f hequiv, d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 hc).2,
    map_zero]

/-- A compatible pair sends continuous degree-two cocycles to continuous degree-two cocycles. -/
theorem cochainsMap2_mem_Z2 (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    {c : G × G → M} (hc : c ∈ Z2 G M) :
    cochainsMap2 (φ : H →* G) f c ∈ Z2 H N := by
  refine mem_Z2_iff.2 ⟨continuous_cochainsMap2 φ f hf (mem_Z2_iff.1 hc).1,
    d2_apply_eq_zero_iff.1 ?_⟩
  ext ⟨h, k, j⟩
  rw [d2_cochainsMap2_apply (φ : H →* G) f hequiv, d2_apply_eq_zero_iff.2 (mem_Z2_iff.1 hc).2,
    Pi.zero_apply, map_zero, Pi.zero_apply]

/-- The pullback of continuous degree-one cocycles along a compatible pair, sending a cocycle `c`
to `h ↦ f (c (φ h))`. -/
def cocyclesMap1 (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) : Z1 G M →+ Z1 H N :=
  AddMonoidHom.codRestrict ((cochainsMap1 (φ : H →* G) f).domRestrict (Z1 G M))
    (Z1 H N) fun c => cochainsMap1_mem_Z1 G M H N φ f hf hequiv c.property

/-- The underlying cochain of `cocyclesMap1` is the degree-one cochain pullback. -/
@[simp]
theorem coe_cocyclesMap1 (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (c : Z1 G M) :
    (cocyclesMap1 G M H N φ f hf hequiv c : H → N) = cochainsMap1 (φ : H →* G) f c := by
  ext h
  rfl

/-- The defining formula for the degree-one cocycle pullback, the pointwise form of
`coe_cocyclesMap1`. -/
theorem cocyclesMap1_apply (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (c : Z1 G M) (h : H) :
    (cocyclesMap1 G M H N φ f hf hequiv c : H → N) h =
      f ((c : G → M) (φ h)) :=
  by rfl

/-- Pullback of continuous cocycles along the identity compatible pair is the identity. -/
@[simp]
theorem cocyclesMap1_id (hid : ∀ (g : G) (m : M),
    (AddMonoidHom.id M) ((ContinuousMonoidHom.id G) g • m) = g • (AddMonoidHom.id M) m :=
      fun _ _ => rfl) :
    cocyclesMap1 G M G M (ContinuousMonoidHom.id G) (AddMonoidHom.id M) continuous_id hid =
      AddMonoidHom.id _ := by
  ext c g
  simp only [cocyclesMap1_apply, ContinuousMonoidHom.coe_id, id_eq, AddMonoidHom.id_apply]

/-- Pullback of continuous cocycles along a composite compatible pair is the composite of the
pullbacks: it is contravariant in the group homomorphism and covariant in the coefficient map.
The compatibility of the composite pair follows from `ContinuousMonoidHom.comp_map_smul`. -/
theorem cocyclesMap1_comp
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (K : Type uK) [Monoid K] [TopologicalSpace K]
    (P : Type uP) [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribSMul K P]
    (ψ : K →ₜ* H) (q : N →+ P) (hq : Continuous q)
    (hequivq : ∀ (k : K) (n : N), q (ψ k • n) = k • q n)
    (hcomp : ∀ (k : K) (m : M), (q.comp f) ((φ.comp ψ) k • m) = k • (q.comp f) m :=
      fun k m => (congrArg q (hequiv (ψ k) m)).trans (hequivq k (f m))) :
    cocyclesMap1 G M K P (φ.comp ψ) (q.comp f) (hq.comp hf) hcomp =
      (cocyclesMap1 H N K P ψ q hq hequivq).comp
        (cocyclesMap1 G M H N φ f hf hequiv) := by
  ext c k
  simp only [cocyclesMap1_apply, AddMonoidHom.comp_apply, ContinuousMonoidHom.coe_comp,
    Function.comp_apply]

/-- The pullback of continuous degree-two cocycles along a compatible pair. -/
def cocyclesMap2 (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) : Z2 G M →+ Z2 H N :=
  AddMonoidHom.codRestrict ((cochainsMap2 (φ : H →* G) f).domRestrict (Z2 G M))
    (Z2 H N) fun c => cochainsMap2_mem_Z2 G M H N φ f hf hequiv c.property

/-- The underlying cochain of `cocyclesMap2` is the degree-two cochain pullback. -/
@[simp]
theorem coe_cocyclesMap2 (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (c : Z2 G M) :
    (cocyclesMap2 G M H N φ f hf hequiv c : H × H → N) =
      cochainsMap2 (φ : H →* G) f c := by
  ext p
  rfl

/-- The defining formula for the degree-two cocycle pullback. -/
theorem cocyclesMap2_apply (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (c : Z2 G M) (h k : H) :
    (cocyclesMap2 G M H N φ f hf hequiv c : H × H → N) (h, k) =
      f ((c : G × G → M) (φ h, φ k)) :=
  by rfl

/-- Pullback of continuous degree-two cocycles along the identity compatible pair is the
identity. -/
@[simp]
theorem cocyclesMap2_id (hid : ∀ (g : G) (m : M),
    (AddMonoidHom.id M) ((ContinuousMonoidHom.id G) g • m) = g • (AddMonoidHom.id M) m :=
      fun _ _ => rfl) :
    cocyclesMap2 G M G M (ContinuousMonoidHom.id G) (AddMonoidHom.id M) continuous_id hid =
      AddMonoidHom.id _ := by
  ext c p
  obtain ⟨g, h⟩ := p
  simp only [cocyclesMap2_apply, ContinuousMonoidHom.coe_id, id_eq, AddMonoidHom.id_apply]

/-- Pullback of continuous degree-two cocycles respects composition of compatible pairs. -/
theorem cocyclesMap2_comp
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (K : Type uK) [Monoid K] [TopologicalSpace K]
    (P : Type uP) [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribSMul K P]
    (ψ : K →ₜ* H) (q : N →+ P) (hq : Continuous q)
    (hequivq : ∀ (k : K) (n : N), q (ψ k • n) = k • q n)
    (hcomp : ∀ (k : K) (m : M), (q.comp f) ((φ.comp ψ) k • m) = k • (q.comp f) m :=
      fun k m => (congrArg q (hequiv (ψ k) m)).trans (hequivq k (f m))) :
    cocyclesMap2 G M K P (φ.comp ψ) (q.comp f) (hq.comp hf) hcomp =
      (cocyclesMap2 H N K P ψ q hq hequivq).comp
        (cocyclesMap2 G M H N φ f hf hequiv) := by
  ext c p
  obtain ⟨k, l⟩ := p
  simp only [cocyclesMap2_apply, AddMonoidHom.comp_apply, ContinuousMonoidHom.coe_comp,
    Function.comp_apply]

end Cocycles

section Cohomology

variable (G : Type uG) [Monoid G] [TopologicalSpace G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (H : Type uH) [Monoid H] [TopologicalSpace H]
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction H N] [ContinuousSMul H N]

/-- Pullback on the explicit first continuous cohomology group along a compatible pair. -/
def explicitMap1 (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) : H1 G M →+ H1 H N :=
  QuotientAddGroup.map ((B1 G M).addSubgroupOf (Z1 G M))
    ((B1 H N).addSubgroupOf (Z1 H N)) (cocyclesMap1 G M H N φ f hf hequiv)
    fun _ hc => cochainsMap1_mem_B1 (φ : H →* G) f hequiv hc

/-- `explicitMap1` sends the class of a cocycle to the class of its pullback. -/
@[simp]
theorem explicitMap1_mk (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (c : Z1 G M) :
    explicitMap1 G M H N φ f hf hequiv (c : H1 G M) =
      (cocyclesMap1 G M H N φ f hf hequiv c : H1 H N) :=
  QuotientAddGroup.map_mk _ _ _ _ c

/-- Equality of compatible pairs gives equality of the induced maps on explicit `H¹`. -/
theorem explicitMap1_congr_of_eq
    (φ ψ : H →ₜ* G) (f q : M →+ N) {hf : Continuous f} {hq : Continuous q}
    {hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m}
    {hψ : ∀ (h : H) (m : M), q (ψ h • m) = h • q m}
    (hφeq : φ = ψ) (hfeq : f = q) :
    explicitMap1 G M H N φ f hf hφ = explicitMap1 G M H N ψ q hq hψ := by
  subst ψ q
  rfl

/-- Pullback by the identity compatible pair is the identity on explicit `H¹`. -/
@[simp]
theorem explicitMap1_id (hid : ∀ (g : G) (m : M),
    (AddMonoidHom.id M) ((ContinuousMonoidHom.id G) g • m) = g • (AddMonoidHom.id M) m :=
      fun _ _ => rfl) :
    explicitMap1 G M G M (ContinuousMonoidHom.id G) (AddMonoidHom.id M) continuous_id hid =
      AddMonoidHom.id _ := by
  simp only [explicitMap1, cocyclesMap1_id G M hid]
  exact QuotientAddGroup.map_id _

/-- Pullback on explicit `H¹` respects composition of compatible pairs: it is contravariant in the
group homomorphism and covariant in the coefficient map. The compatibility of the composite pair
follows from `ContinuousMonoidHom.comp_map_smul`. -/
theorem explicitMap1_comp
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (K : Type uK) [Monoid K] [TopologicalSpace K]
    (P : Type uP) [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction K P] [ContinuousSMul K P]
    (ψ : K →ₜ* H) (q : N →+ P) (hq : Continuous q)
    (hequivq : ∀ (k : K) (n : N), q (ψ k • n) = k • q n)
    (hcomp : ∀ (k : K) (m : M), (q.comp f) ((φ.comp ψ) k • m) = k • (q.comp f) m :=
      fun k m => (congrArg q (hequiv (ψ k) m)).trans (hequivq k (f m))) :
    explicitMap1 G M K P (φ.comp ψ) (q.comp f) (hq.comp hf) hcomp =
      (explicitMap1 H N K P ψ q hq hequivq).comp
        (explicitMap1 G M H N φ f hf hequiv) := by
  simp only [explicitMap1, cocyclesMap1_comp G M H N φ f hf hequiv K P ψ q hq hequivq hcomp]
  exact (QuotientAddGroup.map_comp_map _ _ _ _ _ _ _).symm

/-- **Commuting squares of compatible pairs commute on explicit `H¹`**: if the composites
`φ ∘ ψ = φ' ∘ ψ'` of the group homomorphisms and `q ∘ f = q' ∘ f'` of the coefficient maps agree,
then pulling back along `(φ, f)` and then `(ψ, q)` agrees with pulling back along `(φ', f')` and
then `(ψ', q')`. This combines `explicitMap1_comp` and `explicitMap1_congr_of_eq` without asking
for the compatibility hypotheses of the composite pairs. -/
theorem explicitMap1_explicitMap1_of_comp_eq
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (K : Type uK) [Monoid K] [TopologicalSpace K]
    (P : Type uP) [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction K P] [ContinuousSMul K P]
    (ψ : K →ₜ* H) (q : N →+ P) (hq : Continuous q)
    (hequivq : ∀ (k : K) (n : N), q (ψ k • n) = k • q n)
    {H' : Type*} [Monoid H'] [TopologicalSpace H']
    {N' : Type*} [AddCommGroup N'] [TopologicalSpace N'] [IsTopologicalAddGroup N']
    [DistribMulAction H' N'] [ContinuousSMul H' N']
    (φ' : H' →ₜ* G) (f' : M →+ N') (hf' : Continuous f')
    (hequiv' : ∀ (h : H') (m : M), f' (φ' h • m) = h • f' m)
    (ψ' : K →ₜ* H') (q' : N' →+ P) (hq' : Continuous q')
    (hequivq' : ∀ (k : K) (n : N'), q' (ψ' k • n) = k • q' n)
    (hφ : φ.comp ψ = φ'.comp ψ') (hqf : q.comp f = q'.comp f') (x : H1 G M) :
    explicitMap1 H N K P ψ q hq hequivq (explicitMap1 G M H N φ f hf hequiv x) =
      explicitMap1 H' N' K P ψ' q' hq' hequivq' (explicitMap1 G M H' N' φ' f' hf' hequiv' x) := by
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← explicitMap1_comp G M H N φ f hf hequiv K P ψ q hq hequivq,
    ← explicitMap1_comp G M H' N' φ' f' hf' hequiv' K P ψ' q' hq' hequivq']
  exact DFunLike.congr_fun (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ hφ hqf) x

/-- Pullback along a compatible pair made of a continuous multiplicative equivalence and an additive
equivalence of coefficients is an additive equivalence on explicit first continuous cohomology.
Both directions of the coefficient equivalence are required to be continuous; for discrete
coefficient modules this follows automatically from discreteness. -/
def explicitMap1Equiv
    (φ : H ≃ₜ* G) (e : M ≃+ N) (he : Continuous e) (he' : Continuous e.symm)
    (hequiv : ∀ (h : H) (m : M), e (φ h • m) = h • e m) : H1 G M ≃+ H1 H N := by
  have hequiv' : ∀ (g : G) (n : N), e.symm (φ.symm g • n) = g • e.symm n :=
    AddEquiv.symm_map_smul_of_map_smul_of_rightInverse e φ φ.symm φ.apply_symm_apply hequiv
  exact
    { toFun := explicitMap1 G M H N φ.toContinuousMonoidHom e.toAddMonoidHom he hequiv
      invFun := explicitMap1 H N G M φ.symm.toContinuousMonoidHom e.symm.toAddMonoidHom he' hequiv'
      left_inv := fun x => DFunLike.congr_fun
        ((explicitMap1_comp G M H N φ.toContinuousMonoidHom e.toAddMonoidHom he hequiv
          G M φ.symm.toContinuousMonoidHom e.symm.toAddMonoidHom he' hequiv').symm.trans
          ((explicitMap1_congr_of_eq G M G M
            (φ.toContinuousMonoidHom.comp φ.symm.toContinuousMonoidHom) (ContinuousMonoidHom.id G)
            (e.symm.toAddMonoidHom.comp e.toAddMonoidHom) (AddMonoidHom.id M)
            (hq := continuous_id) (hψ := fun _ _ => rfl)
            (ContinuousMonoidHom.ext φ.apply_symm_apply)
            (AddMonoidHom.ext e.symm_apply_apply)).trans (explicitMap1_id G M))) x
      right_inv := fun x => DFunLike.congr_fun
        ((explicitMap1_comp H N G M φ.symm.toContinuousMonoidHom e.symm.toAddMonoidHom he' hequiv'
          H N φ.toContinuousMonoidHom e.toAddMonoidHom he hequiv).symm.trans
          ((explicitMap1_congr_of_eq H N H N
            (φ.symm.toContinuousMonoidHom.comp φ.toContinuousMonoidHom) (ContinuousMonoidHom.id H)
            (e.toAddMonoidHom.comp e.symm.toAddMonoidHom) (AddMonoidHom.id N)
            (hq := continuous_id) (hψ := fun _ _ => rfl)
            (ContinuousMonoidHom.ext φ.symm_apply_apply)
            (AddMonoidHom.ext e.apply_symm_apply)).trans (explicitMap1_id H N))) x
      map_add' := map_add
        (explicitMap1 G M H N φ.toContinuousMonoidHom e.toAddMonoidHom he hequiv) }

/-- The equivalence on explicit `H¹` is the pullback along its forward compatible pair. -/
@[simp]
theorem explicitMap1Equiv_apply
    (φ : H ≃ₜ* G) (e : M ≃+ N) (he : Continuous e) (he' : Continuous e.symm)
    (hequiv : ∀ (h : H) (m : M), e (φ h • m) = h • e m) (x : H1 G M) :
    explicitMap1Equiv G M H N φ e he he' hequiv x =
      explicitMap1 G M H N φ.toContinuousMonoidHom e.toAddMonoidHom he hequiv x :=
  (rfl)

/-- The inverse of the equivalence on explicit `H¹` is the pullback along the inverse compatible
pair. -/
@[simp]
theorem explicitMap1Equiv_symm_apply
    (φ : H ≃ₜ* G) (e : M ≃+ N) (he : Continuous e) (he' : Continuous e.symm)
    (hequiv : ∀ (h : H) (m : M), e (φ h • m) = h • e m) (x : H1 H N) :
    (explicitMap1Equiv G M H N φ e he he' hequiv).symm x =
      explicitMap1 H N G M φ.symm.toContinuousMonoidHom e.symm.toAddMonoidHom he'
        (AddEquiv.symm_map_smul_of_map_smul_of_rightInverse e φ φ.symm φ.apply_symm_apply
          hequiv) x :=
  (rfl)

/-- Pullback on the explicit second continuous cohomology group along a compatible pair. -/
def explicitMap2 [ContinuousMul G] [ContinuousMul H]
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) : H2 G M →+ H2 H N :=
  QuotientAddGroup.map ((B2 G M).addSubgroupOf (Z2 G M))
    ((B2 H N).addSubgroupOf (Z2 H N)) (cocyclesMap2 G M H N φ f hf hequiv)
    fun _ hc => cochainsMap2_mem_B2 (φ := φ) f hf hequiv hc

/-- `explicitMap2` sends the class of a cocycle to the class of its pullback. -/
@[simp]
theorem explicitMap2_mk [ContinuousMul G] [ContinuousMul H]
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (c : Z2 G M) :
    explicitMap2 G M H N φ f hf hequiv (c : H2 G M) =
      (cocyclesMap2 G M H N φ f hf hequiv c : H2 H N) :=
  QuotientAddGroup.map_mk _ _ _ _ c

/-- Equality of compatible pairs gives equality of the induced maps on explicit `H²`. -/
theorem explicitMap2_congr_of_eq [ContinuousMul G] [ContinuousMul H]
    (φ ψ : H →ₜ* G) (f q : M →+ N) {hf : Continuous f} {hq : Continuous q}
    {hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m}
    {hψ : ∀ (h : H) (m : M), q (ψ h • m) = h • q m}
    (hφeq : φ = ψ) (hfeq : f = q) :
    explicitMap2 G M H N φ f hf hφ = explicitMap2 G M H N ψ q hq hψ := by
  subst ψ q
  rfl

/-- Pullback by the identity compatible pair is the identity on explicit `H²`. -/
@[simp]
theorem explicitMap2_id [ContinuousMul G] (hid : ∀ (g : G) (m : M),
    (AddMonoidHom.id M) ((ContinuousMonoidHom.id G) g • m) = g • (AddMonoidHom.id M) m :=
      fun _ _ => rfl) :
    explicitMap2 G M G M (ContinuousMonoidHom.id G) (AddMonoidHom.id M) continuous_id hid =
      AddMonoidHom.id _ := by
  simp only [explicitMap2, cocyclesMap2_id G M hid]
  exact QuotientAddGroup.map_id _

/-- Pullback on explicit `H²` respects composition of compatible pairs. -/
theorem explicitMap2_comp
    [ContinuousMul G] [ContinuousMul H]
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (K : Type uK) [Monoid K] [TopologicalSpace K] [ContinuousMul K]
    (P : Type uP) [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction K P] [ContinuousSMul K P]
    (ψ : K →ₜ* H) (q : N →+ P) (hq : Continuous q)
    (hequivq : ∀ (k : K) (n : N), q (ψ k • n) = k • q n)
    (hcomp : ∀ (k : K) (m : M), (q.comp f) ((φ.comp ψ) k • m) = k • (q.comp f) m :=
      fun k m => (congrArg q (hequiv (ψ k) m)).trans (hequivq k (f m))) :
    explicitMap2 G M K P (φ.comp ψ) (q.comp f) (hq.comp hf) hcomp =
      (explicitMap2 H N K P ψ q hq hequivq).comp
        (explicitMap2 G M H N φ f hf hequiv) := by
  simp only [explicitMap2, cocyclesMap2_comp G M H N φ f hf hequiv K P ψ q hq hequivq hcomp]
  exact (QuotientAddGroup.map_comp_map _ _ _ _ _ _ _).symm

/-- Pullback along a compatible pair made of a continuous multiplicative equivalence and an additive
equivalence of coefficients is an additive equivalence on explicit second continuous cohomology.
Both directions of the coefficient equivalence are required to be continuous; for discrete
coefficient modules this follows automatically from discreteness. -/
def explicitMap2Equiv [ContinuousMul G] [ContinuousMul H]
    (φ : H ≃ₜ* G) (e : M ≃+ N) (he : Continuous e) (he' : Continuous e.symm)
    (hequiv : ∀ (h : H) (m : M), e (φ h • m) = h • e m) : H2 G M ≃+ H2 H N := by
  have hequiv' : ∀ (g : G) (n : N), e.symm (φ.symm g • n) = g • e.symm n :=
    AddEquiv.symm_map_smul_of_map_smul_of_rightInverse e φ φ.symm φ.apply_symm_apply hequiv
  exact
    { toFun := explicitMap2 G M H N φ.toContinuousMonoidHom e.toAddMonoidHom he hequiv
      invFun := explicitMap2 H N G M φ.symm.toContinuousMonoidHom e.symm.toAddMonoidHom he' hequiv'
      left_inv := fun x => DFunLike.congr_fun
        ((explicitMap2_comp G M H N φ.toContinuousMonoidHom e.toAddMonoidHom he hequiv
          G M φ.symm.toContinuousMonoidHom e.symm.toAddMonoidHom he' hequiv').symm.trans
          ((explicitMap2_congr_of_eq G M G M
            (φ.toContinuousMonoidHom.comp φ.symm.toContinuousMonoidHom) (ContinuousMonoidHom.id G)
            (e.symm.toAddMonoidHom.comp e.toAddMonoidHom) (AddMonoidHom.id M)
            (hq := continuous_id) (hψ := fun _ _ => rfl)
            (ContinuousMonoidHom.ext φ.apply_symm_apply)
            (AddMonoidHom.ext e.symm_apply_apply)).trans (explicitMap2_id G M))) x
      right_inv := fun x => DFunLike.congr_fun
        ((explicitMap2_comp H N G M φ.symm.toContinuousMonoidHom e.symm.toAddMonoidHom he' hequiv'
          H N φ.toContinuousMonoidHom e.toAddMonoidHom he hequiv).symm.trans
          ((explicitMap2_congr_of_eq H N H N
            (φ.symm.toContinuousMonoidHom.comp φ.toContinuousMonoidHom) (ContinuousMonoidHom.id H)
            (e.toAddMonoidHom.comp e.symm.toAddMonoidHom) (AddMonoidHom.id N)
            (hq := continuous_id) (hψ := fun _ _ => rfl)
            (ContinuousMonoidHom.ext φ.symm_apply_apply)
            (AddMonoidHom.ext e.apply_symm_apply)).trans (explicitMap2_id H N))) x
      map_add' := map_add (explicitMap2 G M H N φ.toContinuousMonoidHom e.toAddMonoidHom he hequiv)
        }

/-- The equivalence on explicit `H²` is the pullback along its forward compatible pair. -/
@[simp]
theorem explicitMap2Equiv_apply [ContinuousMul G] [ContinuousMul H]
    (φ : H ≃ₜ* G) (e : M ≃+ N) (he : Continuous e) (he' : Continuous e.symm)
    (hequiv : ∀ (h : H) (m : M), e (φ h • m) = h • e m) (x : H2 G M) :
    explicitMap2Equiv G M H N φ e he he' hequiv x =
      explicitMap2 G M H N φ.toContinuousMonoidHom e.toAddMonoidHom he hequiv x :=
  (rfl)

/-- The inverse of the equivalence on explicit `H²` is the pullback along the inverse compatible
pair. -/
@[simp]
theorem explicitMap2Equiv_symm_apply [ContinuousMul G] [ContinuousMul H]
    (φ : H ≃ₜ* G) (e : M ≃+ N) (he : Continuous e) (he' : Continuous e.symm)
    (hequiv : ∀ (h : H) (m : M), e (φ h • m) = h • e m) (x : H2 H N) :
    (explicitMap2Equiv G M H N φ e he he' hequiv).symm x =
      explicitMap2 H N G M φ.symm.toContinuousMonoidHom e.symm.toAddMonoidHom he'
        (AddEquiv.symm_map_smul_of_map_smul_of_rightInverse e φ φ.symm φ.apply_symm_apply
          hequiv) x :=
  (rfl)

end Cohomology
section CoefficientMaps

variable (G : Type uG) [Monoid G] [TopologicalSpace G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The coefficient map on explicit `H¹` induced by a continuous equivariant additive
homomorphism. -/
def explicitCoeff1 {N : Type uN} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) (hf : Continuous f) : H1 G M →+ H1 G N :=
  explicitMap1 G M G N (ContinuousMonoidHom.id G) f hf fun g m => f.map_smul g m

/-- A coefficient map sends a `1`-cocycle class to the class obtained by postcomposition. -/
@[simp]
theorem explicitCoeff1_mk {N : Type uN} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) (hf : Continuous f) (c : Z1 G M) :
    explicitCoeff1 G M f hf (c : H1 G M) =
      (cocyclesMap1 G M G N (ContinuousMonoidHom.id G) f hf
        (fun g m => f.map_smul g m) c : H1 G N) :=
  explicitMap1_mk G M G N _ _ _ _ c

/-- A coefficient map on explicit `H¹` is the compatible-pair pullback along the identity of the
group, the degree-one counterpart of
`TauCeti.ContCohomology.explicitCoeff0_eq_explicitMap0`. -/
theorem explicitCoeff1_eq_explicitMap1 {N : Type uN} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) (hf : Continuous f) :
    explicitCoeff1 G M f hf =
      explicitMap1 G M G N (ContinuousMonoidHom.id G) f hf (fun g m => f.map_smul g m) := by
  rfl

/-- The identity coefficient map induces the identity on explicit `H¹`. -/
@[simp]
theorem explicitCoeff1_id :
    explicitCoeff1 G M (DistribMulActionHom.id G) continuous_id = AddMonoidHom.id _ :=
  explicitMap1_id G M fun _ _ => rfl

/-- The coefficient map on explicit `H²` induced by a continuous equivariant additive
homomorphism. -/
def explicitCoeff2 [ContinuousMul G]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) (hf : Continuous f) : H2 G M →+ H2 G N :=
  explicitMap2 G M G N (ContinuousMonoidHom.id G) f hf fun g m => f.map_smul g m

/-- A coefficient map sends a `2`-cocycle class to the class obtained by postcomposition. -/
@[simp]
theorem explicitCoeff2_mk [ContinuousMul G]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) (hf : Continuous f) (c : Z2 G M) :
    explicitCoeff2 G M f hf (c : H2 G M) =
      (cocyclesMap2 G M G N (ContinuousMonoidHom.id G) f hf
        (fun g m => f.map_smul g m) c : H2 G N) :=
  explicitMap2_mk G M G N _ _ _ _ c

/-- A coefficient map on explicit `H²` is the compatible-pair pullback along the identity of the
group. -/
theorem explicitCoeff2_eq_explicitMap2 [ContinuousMul G]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) (hf : Continuous f) :
    explicitCoeff2 G M f hf =
      explicitMap2 G M G N (ContinuousMonoidHom.id G) f hf (fun g m => f.map_smul g m) := by
  rfl
end CoefficientMaps
end TauCeti.ContCohomology
#check @TauCeti.ContCohomology.explicitMap1Equiv
#print axioms TauCeti.ContCohomology.explicitMap1Equiv
#check @TauCeti.ContCohomology.explicitMap2Equiv
#print axioms TauCeti.ContCohomology.explicitMap2Equiv
#check @TauCeti.ContCohomology.explicitCoeff2
#print axioms TauCeti.ContCohomology.explicitCoeff2
