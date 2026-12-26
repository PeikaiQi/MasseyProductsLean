import Infinity15
/- Selected Tau Ceti sources adapted for Lean 4.33.1. -/
set_option linter.all false
set_option maxHeartbeats 1500000
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
namespace TauCeti.ContCohomology

/-- A **defining system** for the `n`-fold Massey product of the `1`-cochains
`χ 0, …, χ (n - 1)`, with coefficients in a topological ring `R` on which `Γ` acts trivially.

The entries `entry i j : Γ → R` are continuous `1`-cochains. The adjacent entries are the given
cochains, and for `i < j` with `(i, j) ≠ (0, n)` the entry satisfies Kraines' defining equation
`d a i j = - ∑_{i < m < j} a i m ∪ a m j`: the entries multiply like the entries of an
upper-unitriangular matrix (`entry_mul`). The entries with `j ≤ i`, and the corner entry `(0, n)`
when `n ≥ 2`, are zero (`entry_eq_zero`), so that a defining system is determined by its permitted
entries; for `n = 1` the corner is the adjacent entry `χ 0`. -/
@[ext]
structure DefiningSystem (Γ : Type*) [Mul Γ] [TopologicalSpace Γ] (R : Type*) [Ring R]
    [TopologicalSpace R] (n : ℕ) (χ : Fin n → Γ → R) where
  /-- The `(i, j)` entry, a `1`-cochain. -/
  entry : Fin (n + 1) → Fin (n + 1) → Γ → R
  /-- Every entry is continuous. -/
  continuous_entry : ∀ i j, Continuous (entry i j)
  /-- The adjacent entries are the given cochains. -/
  entry_castSucc_succ : ∀ i : Fin n, entry i.castSucc i.succ = χ i
  /-- The defining equation `d a i j = - ∑_{i < m < j} a i m ∪ a m j` away from the corner. -/
  entry_mul : ∀ i j : Fin (n + 1), i < j → ¬ (i = 0 ∧ j = Fin.last n) → ∀ g h : Γ,
    entry i j (g * h) =
      entry i j g + entry i j h + ∑ m ∈ Finset.Ioo i j, entry i m g * entry m j h
  /-- The entries that are not permitted vanish: those on or below the diagonal, and the corner
  `(0, n)` when it is not adjacent. -/
  entry_eq_zero : ∀ i j : Fin (n + 1), (j ≤ i ∨ (i = 0 ∧ j = Fin.last n ∧ 2 ≤ n)) →
    entry i j = 0

namespace DefiningSystem

attribute [simp] entry_castSucc_succ

variable {Γ : Type*} [Mul Γ] [TopologicalSpace Γ] {R : Type*} [Ring R] [TopologicalSpace R]
  {n : ℕ} {χ : Fin n → Γ → R}

/-- The **value** of a defining system: the `2`-cochain `- ∑_{0 < m < n} a 0 m ∪ a m n`, that is
`(g, h) ↦ - ∑_{0 < m < n} a 0 m g * a m n h`. -/
def value (D : DefiningSystem Γ R n χ) (x : Γ × Γ) : R :=
  -∑ m ∈ Finset.Ioo (0 : Fin (n + 1)) (Fin.last n), D.entry 0 m x.1 * D.entry m (Fin.last n) x.2

@[simp]
theorem value_apply (D : DefiningSystem Γ R n χ) (g h : Γ) :
    D.value (g, h) =
      -∑ m ∈ Finset.Ioo (0 : Fin (n + 1)) (Fin.last n), D.entry 0 m g * D.entry m (Fin.last n) h :=
  (rfl)

/-- The inputs of a Massey product that has a defining system are continuous. -/
theorem continuous_adjacent (D : DefiningSystem Γ R n χ) (i : Fin n) : Continuous (χ i) :=
  D.entry_castSucc_succ i ▸ D.continuous_entry _ _

end DefiningSystem

variable {Γ : Type*} [Mul Γ] [TopologicalSpace Γ] {R : Type*} [Ring R] [TopologicalSpace R]
  {n : ℕ}

/-- The `n`-fold Massey product of `χ` is **defined**: it has a defining system. -/
def MasseyDefined (χ : Fin n → Γ → R) : Prop :=
  Nonempty (DefiningSystem Γ R n χ)

/-- The `n`-fold Massey product of `χ` **contains zero**: some defining system has value the
coboundary `(g, h) ↦ f h - f (g * h) + f g` of a continuous `1`-cochain `f`. -/
def MasseyContainsZero (χ : Fin n → Γ → R) : Prop :=
  ∃ D : DefiningSystem Γ R n χ, ∃ f : Γ → R, Continuous f ∧
    ∀ g h : Γ, D.value (g, h) = f h - f (g * h) + f g

theorem masseyDefined_iff (χ : Fin n → Γ → R) :
    MasseyDefined χ ↔ Nonempty (DefiningSystem Γ R n χ) :=
  Iff.rfl

theorem masseyContainsZero_iff (χ : Fin n → Γ → R) :
    MasseyContainsZero χ ↔ ∃ D : DefiningSystem Γ R n χ, ∃ f : Γ → R, Continuous f ∧
      ∀ g h : Γ, D.value (g, h) = f h - f (g * h) + f g :=
  Iff.rfl

/-- A Massey product that contains zero is defined. -/
theorem MasseyContainsZero.masseyDefined {χ : Fin n → Γ → R} (h : MasseyContainsZero χ) :
    MasseyDefined χ :=
  let ⟨D, _⟩ := h
  ⟨D⟩

end TauCeti.ContCohomology

namespace TauCeti.ContCohomology
universe u vA vB vC
@[ext]
structure DiscreteShortExact (G : Type u) [Monoid G]
    (A : Type vA) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
    (B : Type vB) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
    (C : Type vC) [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] where
  /-- The inclusion `A → B`. -/
  incl : A →+ B
  /-- The projection `B → C`. -/
  proj : B →+ C
  /-- The inclusion is `G`-equivariant. -/
  incl_equivariant : ∀ (g : G) (a : A), incl (g • a) = g • incl a
  /-- The projection is `G`-equivariant. -/
  proj_equivariant : ∀ (g : G) (b : B), proj (g • b) = g • proj b
  /-- Exactness on the left. -/
  incl_injective : Function.Injective incl
  /-- Exactness on the right. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness in the middle: `proj b = 0` exactly when `b` comes from `A`. -/
  exact : Function.Exact incl proj

namespace DiscreteShortExact

section Basic

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The composite `A → B → C` vanishes. -/
@[simp]
theorem proj_incl (a : A) : S.proj (S.incl a) = 0 := S.exact.apply_apply_eq_zero a

/-- The inclusion of a short exact sequence, bundled as an equivariant additive homomorphism. -/
def inclDistribMulActionHom : A →+[G] B where
  toAddMonoidHom := S.incl
  map_smul' := S.incl_equivariant

/-- The projection of a short exact sequence, bundled as an equivariant additive homomorphism. -/
def projDistribMulActionHom : B →+[G] C where
  toAddMonoidHom := S.proj
  map_smul' := S.proj_equivariant

end Basic
end DiscreteShortExact
end TauCeti.ContCohomology
namespace Matrix
variable {m R : Type*}
/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
def IsUpperUnitriangular [LT m] [Zero R] [One R] (M : Matrix m m R) : Prop :=
  M.IsUpperTriangular ∧ ∀ i, M i i = 1

/-- Upper unitriangularity consists of upper triangularity and diagonal entries equal to one. -/
theorem isUpperUnitriangular_def [LT m] [Zero R] [One R] (M : Matrix m m R) :
    M.IsUpperUnitriangular ↔ M.IsUpperTriangular ∧ ∀ i, M i i = 1 :=
  Iff.rfl

/-- A matrix is upper unitriangular exactly when its entries strictly below the diagonal vanish
and its diagonal entries are one. -/
theorem isUpperUnitriangular_iff [LT m] [Zero R] [One R] (M : Matrix m m R) :
    M.IsUpperUnitriangular ↔ (∀ ⦃i j⦄, j < i → M i j = 0) ∧ ∀ i, M i i = 1 :=
  Iff.rfl

/-- An upper-unitriangular matrix is upper triangular. -/
theorem IsUpperUnitriangular.isUpperTriangular [LT m] [Zero R] [One R]
    {M : Matrix m m R} (hM : M.IsUpperUnitriangular) : M.IsUpperTriangular :=
  (isUpperUnitriangular_def M).1 hM |>.1

/-- Every diagonal entry of an upper-unitriangular matrix is one. -/
theorem IsUpperUnitriangular.apply_diag [LT m] [Zero R] [One R]
    {M : Matrix m m R} (hM : M.IsUpperUnitriangular) (i : m) : M i i = 1 :=
  ((isUpperUnitriangular_def M).1 hM).2 i

theorem IsUpperUnitriangular.mul {T p : Type*} [Semiring T] [Fintype p]
    [LinearOrder p] {M N : Matrix p p T} (hM : M.IsUpperUnitriangular)
    (hN : N.IsUpperUnitriangular) : (M * N).IsUpperUnitriangular := by
  constructor
  · intro i j h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < i
    · rw [hM.1 hk, zero_mul]
    · rw [hN.1 (lt_of_lt_of_le h (le_of_not_gt hk)),mul_zero]
  · intro i
    rw [Matrix.mul_apply,Finset.sum_eq_single i,hM.2,hN.2,one_mul]
    · intro k _ h
      rcases lt_or_gt_of_ne h with l|l
      · rw [hM.1 l,zero_mul]
      · rw [hN.1 l,mul_zero]
    · simp
theorem IsUpperUnitriangular.mul_apply_of_lt {T p : Type*} [NonAssocSemiring T] [Fintype p]
    [LinearOrder p] [LocallyFiniteOrder p] {M N : Matrix p p T} (hM : M.IsUpperUnitriangular)
    (hN : N.IsUpperUnitriangular) {i j : p} (hij : i < j) :
    (M * N) i j = M i j + N i j + ∑ k ∈ Finset.Ioo i j, M i k * N k j := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc i j))]
  · rw [Finset.Icc_eq_cons_Ioc hij.le, Finset.sum_cons, Finset.Ioc_eq_cons_Ioo hij,
      Finset.sum_cons, hM.apply_diag, hN.apply_diag, one_mul, mul_one]
    abel
  · intro k _ hk
    rcases lt_trichotomy k i with hki | rfl | hik
    · rw [hM.isUpperTriangular hki, zero_mul]
    · exact absurd (Finset.left_mem_Icc.2 hij.le) hk
    · have hjk : j < k := lt_of_not_ge fun hkj ↦ hk (Finset.mem_Icc.2 ⟨hik.le, hkj⟩)
      rw [hN.isUpperTriangular hjk, mul_zero]


end Matrix
namespace MasseyResearch
def penultimate {n : ℕ} (_h : 3≤n) : Fin (n+1) := ⟨n-1,by omega⟩
end MasseyResearch
open Matrix TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G R : Type} [Group G] [TopologicalSpace G] [Field R] [TopologicalSpace R]
  {n : ℕ} {χ : Fin n → G → R} (D : DefiningSystem G R n χ)
abbrev Positions (n : ℕ) := Fin (n+1)
structure PrefixInterval (n : ℕ) where
  indices : Finset (Positions n)
  between : ∀ {i j k}, i ∈ indices → j ∈ indices → i < k → k < j → k ∈ indices
  proper : ¬ (0 ∈ indices ∧ Fin.last n ∈ indices)

variable (S : PrefixInterval n)
local instance (priority := 2000) : DecidableEq (↥S.indices) := LinearOrder.toDecidableEq
def blockMatrix (g : G) : Matrix S.indices S.indices R :=
  Matrix.of fun i j => if i=j then 1 else D.entry i.val j.val g

theorem blockUnitriangular (g : G) : (blockMatrix D S g).IsUpperUnitriangular := by
  rw [isUpperUnitriangular_iff]
  refine ⟨fun i j hji => ?_,fun i => by simp [blockMatrix]⟩
  simp only [blockMatrix,of_apply,if_neg hji.ne']; exact congrFun (D.entry_eq_zero _ _ (Or.inl hji.le)) g

theorem blockMatrixMul (g h : G) : blockMatrix D S (g*h)=blockMatrix D S g * blockMatrix D S h := by
  classical
  ext i j
  have product := (blockUnitriangular D S g).mul (blockUnitriangular D S h)
  rcases lt_trichotomy i j with lt|rfl|gt
  · rw [(blockUnitriangular D S g).mul_apply_of_lt (blockUnitriangular D S h) lt]
    have hc : ¬(i.val=0 ∧ j.val=Fin.last n) := fun he => S.proper ⟨he.1 ▸ i.property,he.2 ▸ j.property⟩
    simp only [blockMatrix,of_apply,if_neg lt.ne,D.entry_mul _ _ lt hc]
    congr 1
    symm
    apply Finset.sum_bij (fun k _ => k.val)
    · intro k hk;obtain ⟨a,b⟩ := Finset.mem_Ioo.mp hk;exact Finset.mem_Ioo.mpr ⟨a,b⟩
    · intro k _ l _ eq;exact Subtype.ext eq
    · intro v hv
      obtain ⟨hi,hj⟩ := Finset.mem_Ioo.mp hv
      exact ⟨⟨v,S.between i.property j.property hi hj⟩,Finset.mem_Ioo.mpr ⟨hi,hj⟩,rfl⟩
    · intro k hk;obtain ⟨l,r⟩ := Finset.mem_Ioo.mp hk
      simp [l.ne,r.ne]
  · exact (blockUnitriangular D S _).2 i |>.trans (product.2 i).symm
  · exact ((blockUnitriangular D S _).1 gt).trans (product.1 gt).symm

theorem blockMatrixOne : blockMatrix D S 1 = 1 := by

  have hu : IsUnit (blockMatrix D S 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular
      (show (blockMatrix D S 1).BlockTriangular id from fun _ _ h => (blockUnitriangular D S 1).1 h)]
    simp [(blockUnitriangular D S 1).2]
  apply hu.mul_left_cancel
  simpa only [one_mul,mul_one] using (blockMatrixMul D S 1 1).symm
def blockRep : Representation R G (S.indices → R) where
  toFun g := (blockMatrix D S g).mulVecLin
  map_one' := by
    change (blockMatrix D S 1).mulVecLin=1
    rw [blockMatrixOne,mulVecLin_one];rfl
  map_mul' g h := by rw [blockMatrixMul,mulVecLin_mul];rfl

def prefixN (n : ℕ) : PrefixInterval n where
  indices := Finset.Iio (Fin.last n)
  between := by simp only [Finset.mem_Iio];exact fun _ hj _ hk => hk.trans hj
  proper := by simp
def prefixM (n : ℕ) (hn : 3≤n) : PrefixInterval n where
  indices := Finset.Iio (penultimate hn)
  between := by simp only [Finset.mem_Iio];exact fun _ hj _ hk => hk.trans hj
  proper := by simp [Fin.not_lt_zero,Fin.le_last]
def quotientN (n : ℕ) : PrefixInterval n where
  indices := Finset.Ioo 0 (Fin.last n)
  between := by intro i j k hi hj l r;exact Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hi).1.trans l,r.trans (Finset.mem_Ioo.mp hj).2⟩
  proper := by simp
def quotientM (n : ℕ) (hn : 3≤n) : PrefixInterval n where
  indices := Finset.Ioo 0 (penultimate hn)
  between := by intro i j k hi hj l r;exact Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hi).1.trans l,r.trans (Finset.mem_Ioo.mp hj).2⟩
  proper := by simp
end
end MasseyResearch
open Matrix TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime]
    {n : ℕ} {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ) (S : PrefixInterval n)
def BlockSpace (_ : DefiningSystem G (ZMod p) n χ) (S : PrefixInterval n) := S.indices → ZMod p
instance blockAdd : AddCommGroup (BlockSpace D S) := inferInstanceAs (AddCommGroup (S.indices → ZMod p))
instance blockModule : Module (ZMod p) (BlockSpace D S) := inferInstanceAs (Module (ZMod p) (S.indices → ZMod p))
instance blockTopology : TopologicalSpace (BlockSpace D S) := inferInstanceAs (TopologicalSpace (S.indices → ZMod p))
instance blockDiscrete : DiscreteTopology (BlockSpace D S) := inferInstanceAs (DiscreteTopology (S.indices → ZMod p))
instance blockFinite : Finite (BlockSpace D S) := inferInstanceAs (Finite (S.indices → ZMod p))
instance blockAction : DistribMulAction G (BlockSpace D S) where
  smul g v := blockRep D S g v
  one_smul v := by change blockRep D S 1 v=v;rw [map_one];rfl
  mul_smul g h v := by change blockRep D S (g*h) v=_;rw [map_mul];rfl
  smul_zero g := (blockRep D S g).map_zero
  smul_add g := (blockRep D S g).map_add

theorem continuousBlockEntry (i j : S.indices) : Continuous (fun g => blockMatrix D S g i j) := by
  by_cases e : i=j
  · simpa only [blockMatrix,Matrix.of_apply,if_pos e] using (continuous_const : Continuous (fun _ : G => (1 : ZMod p)))
  · simpa only [blockMatrix,Matrix.of_apply,if_neg e] using D.continuous_entry i.val j.val

instance blockContinuousAction : ContinuousSMul G (BlockSpace D S) where
  continuous_smul := by
    apply continuous_prod_of_discrete_right.mpr;intro v
    change Continuous (fun g => (blockMatrix D S g).mulVec v)
    apply continuous_pi;intro i
    exact continuous_finsetSum _ (fun j _ => (continuousBlockEntry D S i j).mul continuous_const)

end
end MasseyResearch
open TauCeti TauCeti.ContCohomology Matrix
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime] {n : ℕ} {χ : Fin n → G → ZMod p}
    (D : DefiningSystem G (ZMod p) n χ) {S T : PrefixInterval n} (sub : S.indices⊆T.indices)

abbrev includeIndex (j : S.indices) : T.indices := ⟨j.val,sub j.property⟩
def zeroPadding (v : BlockSpace D S) : BlockSpace D T :=
  fun j => if hj : j.val∈S.indices then v ⟨j.val,hj⟩ else 0
def dropCoordinates (v : BlockSpace D T) : BlockSpace D S := fun j => v (includeIndex sub j)

theorem sumOnSubblock (f : T.indices → ZMod p) (hz : ∀ i : T.indices, i.val∉S.indices → f i=0) :
    (∑ i : T.indices, f i) = ∑ j : S.indices, f (includeIndex sub j) := by
  classical
  symm
  apply Finset.sum_bij_ne_zero (fun j _ _ => includeIndex sub j)
  · simp
  · intro i _ _ j _ _ eq;exact Subtype.ext (congrArg (fun z : T.indices => z.val) eq)
  · intro i _ hi
    have h : i.val∈S.indices := by by_contra no;exact hi (hz i no)
    exact ⟨⟨i.val,h⟩,Finset.mem_univ _,hi,rfl⟩
  · intros;rfl

theorem blockSubentry (g : G) (i j : S.indices) :
    blockMatrix D T g (includeIndex sub i) (includeIndex sub j) = blockMatrix D S g i j := by
  by_cases e : i=j
  · subst j;simp [blockMatrix]
  · have ne : includeIndex sub i ≠ includeIndex sub j := fun eq => e (Subtype.ext (congrArg (fun z : T.indices => z.val) eq))
    simp [blockMatrix,ne,e,includeIndex]

def projectVector (hi : ∀ (i : S.indices) (j : T.indices), i.val≤j.val → j.val∈S.indices) :
    BlockSpace D T →+[G] BlockSpace D S where
  toFun := dropCoordinates D sub
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' g v := by
    funext i
    change (∑ j : T.indices, blockMatrix D T g (includeIndex sub i) j * v j) =
      ∑ j : S.indices, blockMatrix D S g i j * v (includeIndex sub j)
    rw [sumOnSubblock sub _ (fun j hj => by
      have lt : j < includeIndex sub i := lt_of_not_ge (fun e => hj (hi i j e))
      exact mul_eq_zero_of_left ((blockUnitriangular D T g).1 lt) _)]
    simp_rw [blockSubentry]
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology Matrix
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime] {n : ℕ} {χ : Fin n → G → ZMod p}
    (D : DefiningSystem G (ZMod p) n χ) {S T : PrefixInterval n} (sub : S.indices⊆T.indices)
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
variable (k : T.indices)
def atBottom (bot : ∀ j : T.indices, k≤j) : ZMod p →+[G] BlockSpace D T where
  toFun r := (Pi.single (M:=fun _ : T.indices => ZMod p) k r : T.indices → ZMod p)
  map_zero' := by change Pi.single (M:=fun _ : T.indices => ZMod p) k (0:ZMod p)=(0 : T.indices → ZMod p);simp
  map_add' x y := by change Pi.single (M:=fun _ : T.indices => ZMod p) k (x+y)=Pi.single (M:=fun _ : T.indices => ZMod p) k x+Pi.single (M:=fun _ : T.indices => ZMod p) k y;exact Pi.single_add _ _ _
  map_smul' g r := by
    funext j;change Pi.single (M:=fun _ : T.indices => ZMod p) k r j=(blockMatrix D T g).mulVec (Pi.single (M:=fun _ : T.indices => ZMod p) k r) j
    rw [Matrix.mulVec_single]
    by_cases e : j=k
    · subst j;simp [(blockUnitriangular D T g).2 k]
    · simp [Pi.single_apply,e,Ne.symm e,(blockUnitriangular D T g).1 (lt_of_le_of_ne (bot j) (Ne.symm e))]

def cutFirst (bot : ∀ j : T.indices, k≤j) (part : ∀ j : T.indices, j.val∈S.indices ↔ j≠k) :
    DiscreteShortExact G (ZMod p) (BlockSpace D T) (BlockSpace D S) := by
  let proj := projectVector D sub (fun i j le => (part j).mpr (fun eq => by
    have bad : includeIndex sub i=k := le_antisymm (eq ▸ le) (bot _)
    exact (part (includeIndex sub i)).mp i.property bad))
  exact {
    incl := (atBottom D k bot).toAddMonoidHom
    proj := proj.toAddMonoidHom
    incl_equivariant := (atBottom D k bot).map_smul
    proj_equivariant := proj.map_smul
    incl_injective := fun x y eq => by
      have e := congrArg (fun z : BlockSpace D T => z k) eq
      change Pi.single (M:=fun _ : T.indices => ZMod p) k x k=Pi.single (M:=fun _ : T.indices => ZMod p) k y k at e
      simpa using e
    proj_surjective := fun w => ⟨zeroPadding D w,by funext j;change (if hj : j.val∈S.indices then w ⟨_,hj⟩ else 0)=w j;simp [j.property]⟩
    exact := by
      intro y;change dropCoordinates D sub y=0 ↔ ∃ x, (Pi.single (M:=fun _ : T.indices => ZMod p) k x : T.indices → ZMod p)=y
      constructor
      · intro hz;refine ⟨y k,?_⟩;funext j;by_cases eq : j=k
        · subst j;simp
        · have h := congrArg (fun z : BlockSpace D S => z ⟨j.val,(part j).mpr eq⟩) hz
          change y j=0 at h;simp [Pi.single_apply,eq,Ne.symm eq,h]
      · rintro ⟨x,rfl⟩;funext j;have ne := (part (includeIndex sub j)).mp j.property
        change Pi.single (M:=fun _ : T.indices => ZMod p) k x (includeIndex sub j)=0;simp [Pi.single_apply,ne,Ne.symm ne] }
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime] {n : ℕ} {χ : Fin n → G → ZMod p}
    (D : DefiningSystem G (ZMod p) n χ) (hn : 3≤n)
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))

def sequenceZM : DiscreteShortExact G (ZMod p) (BlockSpace D (prefixM n hn)) (BlockSpace D (quotientM n hn)) := by
  have inc : (quotientM n hn).indices ⊆ (prefixM n hn).indices := by intro j hj;simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢;omega
  have hmem : (0 : Positions n)∈(prefixM n hn).indices := by simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff];omega
  apply cutFirst D inc ⟨0,hmem⟩
  · intro j
    have hj := j.property
    change (0:ℕ)≤j.val.val
    simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢ <;> omega
  · intro j
    have hj := j.property
    rw [ne_eq,show (j=⟨0,hmem⟩) ↔ j.val.val=(0 : Positions n).val from ⟨fun eq => eq ▸ rfl,fun eq => Subtype.ext (Fin.ext eq)⟩]
    simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢ <;> omega
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ) (hn : 3≤n)
abbrev smallRow := BlockSpace D (quotientM n hn)
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable {M W : Type} [AddCommGroup M] [Module (ZMod p) M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup W] [Finite W] [TopologicalSpace W] [DiscreteTopology W]
    [DistribMulAction G W] [ContinuousSMul G W]
    (C : Type) [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C] [ContinuousSMul G C]
    {J : Type} {L : J → Type} [∀ j, Group (L j)] [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
    (φ : ∀ j, L j →ₜ* G)
    (E : DiscreteShortExact G (ZMod p) M W)
noncomputable abbrev projectedDual := InternalHom.precomp G (N:=C) E.projDistribMulActionHom
end
end MasseyResearch
#check @TauCeti.ContCohomology.DefiningSystem
#print axioms TauCeti.ContCohomology.DefiningSystem
#check @MasseyResearch.blockRep
#print axioms MasseyResearch.blockRep
#check @MasseyResearch.sequenceZM
#print axioms MasseyResearch.sequenceZM
#check @MasseyResearch.projectedDual
#print axioms MasseyResearch.projectedDual
