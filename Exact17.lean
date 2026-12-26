import Stage17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

/- Local port of selected Tau Ceti continuous cohomology, discrete topology and internal Hom proofs. Apache 2.0. -/
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {A B N : Type*} [AddCommGroup A] [AddCommGroup B] [AddZero N]

/-- **Extension along an injection into a group killed by a prime.** If `p` is prime and `B` is
killed by `p`, every additive homomorphism `φ : A →+ N` extends along an injective additive
homomorphism `f : A →+ B` to a homomorphism `ψ : B →+ N` with `ψ ∘ f = φ`. Only addition and
zero are needed on `N`, with no algebraic laws: the injection has an additive left inverse. -/
theorem AddMonoidHom.exists_comp_eq_of_injective (hB : ∀ b : B, p • b = 0)
    {f : A →+ B} (hf : Function.Injective f) (φ : A →+ N) :
    ∃ ψ : B →+ N, ψ.comp f = φ := by
  have hA : ∀ a : A, p • a = 0 := fun a => hf (by rw [map_nsmul, hB, map_zero])
  let := AddCommGroup.zmodModule hA
  let := AddCommGroup.zmodModule hB
  obtain ⟨g, hg⟩ := (f.toZModLinearMap p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨φ.comp g.toAddMonoidHom, AddMonoidHom.ext fun a => ?_⟩
  simpa using congrArg φ (LinearMap.congr_fun hg a)
end
namespace TauCeti
theorem exists_continuous_lift {X B C : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace C] [DiscreteTopology C] {p : B → C} (hp : Function.Surjective p)
    {f : X → C} (hf : Continuous f) : ∃ e : X → B, Continuous e ∧ ∀ x, p (e x) = f x :=
  ⟨fun x => Function.surjInv hp (f x),
    (continuous_of_discreteTopology (f := Function.surjInv hp)).comp hf,
    fun x => Function.surjInv_eq hp (f x)⟩

/-- **An injective map into a discrete space reflects continuity.** Continuity into the discrete
`B` is local constancy, local constancy descends along an injection, and a locally constant map is
continuous. -/
theorem continuous_of_injective_comp {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [DiscreteTopology B] {f : A → B} (hf : Function.Injective f) {a : X → A}
    (h : Continuous fun x => f (a x)) : Continuous a :=
  (IsLocallyConstant.desc a f ((IsLocallyConstant.iff_continuous _).2 h) hf).continuous
namespace InternalHom
section
variable (G : Type*) [Group G] {M M' : Type*} [AddMonoid M] [AddMonoid M'] [DistribMulAction G M]
  [DistribMulAction G M'] {N : Type*} [AddCommMonoid N] [DistribMulAction G N]
@[simp]
theorem toAddMonoidHom_precomp (f : M →+[G] M') (φ : InternalHom G M' N) :
    (precomp G f φ).toAddMonoidHom = φ.toAddMonoidHom.comp (f : M →+ M') := (rfl)
/- Precomposition with a surjection is injective: `Hom(-, N)` takes surjections to injections. -/
variable {G}
theorem precomp_injective {f : M →+[G] M'} (hf : Function.Surjective f) :
    Function.Injective (precomp G f (N := N)) := by
  intro φ ψ h
  ext m'
  obtain ⟨m, rfl⟩ := hf m'
  exact congrArg (fun χ : InternalHom G M N => evalPairing G χ m) h

/-- Precomposition with `f` is surjective on internal homs as soon as every additive homomorphism
`M →+ N` is the restriction along `f` of an additive homomorphism `M' →+ N`: the extension, with
the conjugation action, is a preimage in the internal hom. -/
theorem precomp_surjective_of_forall_exists_comp_eq {f : M →+[G] M'}
    (h : ∀ φ : M →+ N, ∃ ψ : M' →+ N, ψ.comp f = φ) :
    Function.Surjective (precomp G f (N := N)) := fun φ =>
  let ⟨ψ, hψ⟩ := h φ.toAddMonoidHom
  ⟨of G ψ, InternalHom.ext hψ⟩

end
section Exact

variable {G : Type*} [Group G] {M M' M'' : Type*} [AddMonoid M] [AddGroup M']
  [AddGroup M''] [DistribMulAction G M] [DistribMulAction G M'] [DistribMulAction G M'']
  {N : Type*} [AddCommGroup N] [DistribMulAction G N]

/-- Precomposition along an exact pair `f : M →+[G] M'`, `g : M' →+[G] M''` with `g` surjective is
exact: a homomorphism on `M'` killing the image of `f` factors through `g`. The groups
`M'` and `M''` need not be commutative. -/
theorem exact_precomp (f : M →+[G] M') (g : M' →+[G] M'') (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    Function.Exact (precomp G g (N := N)) (precomp G f) := by
  intro ψ
  constructor
  · intro hψ
    have hker : (g : M' →+ M'').ker ≤ ψ.toAddMonoidHom.ker := by
      intro x hx
      rw [AddMonoidHom.mem_ker] at hx ⊢
      obtain ⟨m, rfl⟩ := (hfg x).mp hx
      exact congrArg (fun χ : InternalHom G M N => evalPairing G χ m) hψ
    refine ⟨of G ((g : M' →+ M'').liftOfSurjective hg ⟨ψ.toAddMonoidHom, hker⟩), ?_⟩
    ext x
    exact (g : M' →+ M'').liftOfRightInverse_comp_apply (Function.surjInv hg)
      (Function.rightInverse_surjInv hg) ⟨ψ.toAddMonoidHom, hker⟩ x
  · rintro ⟨χ, rfl⟩
    ext m
    simp [hfg.apply_apply_eq_zero]

end Exact

section Surjective

variable {G : Type*} [Group G] {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
  [DistribMulAction G M] [DistribMulAction G M'] {N : Type*} [AddCommMonoid N]
  [DistribMulAction G N]

/-- Precomposition with an injection into a module killed by a prime `p` is surjective, for any
`N`: `Hom(-, N)` is exact on the modules killed by `p`. This is
`AddMonoidHom.exists_comp_eq_of_injective` on the internal hom. -/
theorem precomp_surjective {p : ℕ} [Fact p.Prime] (hM' : ∀ x : M', p • x = 0)
    {f : M →+[G] M'} (hf : Function.Injective f) :
    Function.Surjective (precomp G f (N := N)) :=
  precomp_surjective_of_forall_exists_comp_eq fun φ =>
    AddMonoidHom.exists_comp_eq_of_injective hM' (f := (f : M →+ M')) hf φ

end Surjective
section ZMod

variable (G : Type*) {n : ℕ} {A : Type*} [AddCommGroup A] [Module (ZMod n) A]

/-- A homomorphism out of `ZMod n` into a `ZMod n`-module is scalar multiplication by its value at
`1`: it is `ZMod n`-linear, and `x = x • 1`. -/
theorem toAddMonoidHom_apply_eq_smul (φ : InternalHom G (ZMod n) A) (x : ZMod n) :
    φ.toAddMonoidHom x = x • φ.toAddMonoidHom 1 := by
  rw [← ZMod.map_smul φ.toAddMonoidHom x 1, smul_eq_mul, mul_one]

/-- **Homomorphisms out of `ZMod n` are elements.** For a `ZMod n`-module `A`, evaluation at `1`
identifies the internal hom `InternalHom G (ZMod n) A` with `A`, additively; the inverse sends
`a` to `x ↦ x • a`. -/
def zmodEquiv : InternalHom G (ZMod n) A ≃+ A where
  toFun φ := φ.toAddMonoidHom 1
  invFun a := of G
    { toFun x := x • a
      map_zero' := zero_smul (ZMod n) a
      map_add' x y := add_smul x y a }
  left_inv φ :=
    InternalHom.ext (AddMonoidHom.ext fun x => (toAddMonoidHom_apply_eq_smul G φ x).symm)
  right_inv a := one_smul (ZMod n) a
  map_add' _ _ := rfl

end ZMod
end InternalHom
namespace ContCohomology
universe u v
section Invariants

variable (G : Type u) [Monoid G] (M : Type v) [AddCommGroup M] [DistribMulAction G M]

/-- Degree `0` of the explicit complex: the invariants `M^G`. Unlike `H¹` and `H²` this is a
subgroup and not a quotient. It is named because the low-degree corestriction, the connecting
maps and the `(0, q)` and `(q, 0)` cup shapes all need a degree-`0` carrier to be stated
against. Membership is exposed by Mathlib's `FixedPoints.mem_addSubgroup`, which applies directly
to this abbreviation. -/
abbrev H0 : AddSubgroup M := FixedPoints.addSubgroup G M

/-- The kernel of `d⁰` is the group of invariants `H⁰(G, M)`. -/
theorem ker_d0 : (d0 G M).ker = H0 G M := by
  ext m
  simp only [AddMonoidHom.mem_ker, FixedPoints.mem_addSubgroup, funext_iff, d0_apply,
    Pi.zero_apply, sub_eq_zero]
end Invariants

section InjectiveDescent

/-! An injection into a discrete space reflects continuity, whatever the topology of its source
(`TauCeti.continuous_of_injective_comp`), and an injective equivariant map reflects the cocycle
identities, so continuous cocycles descend along such a map. -/

variable {G : Type u} [TopologicalSpace G]
  {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  {φ : A →+ B}

section Mul

variable [Mul G] [DistribSMul G A] [DistribSMul G B]

/-- **A `1`-cochain on `A` lying over a continuous `1`-cocycle on `B` along an injective
equivariant map is one.** Both halves of membership in `Z¹` descend: continuity because an
injection into the discrete `B` reflects it, whatever the topology of `A`, and the cocycle identity
because the map is injective. -/
theorem mem_Z1_of_injective_comp_mem_Z1 (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (a : A), φ (g • a) = g • φ a) {a : G → A} {e : G → B}
    (hae : ∀ g : G, φ (a g) = e g) (he : e ∈ Z1 G B) : a ∈ Z1 G A := by
  obtain ⟨hcont, hcocycle⟩ := mem_Z1_iff.1 he
  refine mem_Z1_iff.2 ⟨continuous_of_injective_comp hφ ?_, fun g h => ?_⟩
  · simpa only [hae] using hcont
  · refine hφ ?_
    simp only [map_add, heq, hae]
    exact hcocycle g h

/-- **A `2`-cochain on `A` lying over a continuous `2`-cocycle on `B` along an injective
equivariant map is one**, the degree-`2` counterpart of
`TauCeti.ContCohomology.mem_Z1_of_injective_comp_mem_Z1`. -/
theorem mem_Z2_of_injective_comp_mem_Z2 (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (a : A), φ (g • a) = g • φ a) {a : G × G → A} {z : G × G → B}
    (haz : ∀ p : G × G, φ (a p) = z p) (hz : z ∈ Z2 G B) : a ∈ Z2 G A := by
  obtain ⟨hcont, hcocycle⟩ := mem_Z2_iff.1 hz
  refine mem_Z2_iff.2 ⟨continuous_of_injective_comp hφ ?_, fun g h j => ?_⟩
  · simpa only [haz] using hcont
  · refine hφ ?_
    simp only [map_add, heq, haz]
    exact hcocycle g h j

end Mul

variable [DistribSMul G A] [DistribSMul G B] [ContinuousSMul G B]

section DegreeOne

variable [Mul G] [IsScalarTower G G B]

/-- **A cochain on `A` lying over a coboundary of `B` along an injective equivariant map is a
continuous `1`-cocycle**: the case `e = d⁰ b` of
`TauCeti.ContCohomology.mem_Z1_of_injective_comp_mem_Z1`, a coboundary being a continuous cocycle
already. -/
theorem mem_Z1_of_injective_comp_eq_d0 (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (a : A), φ (g • a) = g • φ a) {b : B} {a : G → A}
    (hab : ∀ g : G, φ (a g) = g • b - b) : a ∈ Z1 G A :=
  mem_Z1_of_injective_comp_mem_Z1 hφ heq (e := d0 G B b)
    (fun g => (hab g).trans (d0_apply b g).symm) (B1_le_Z1 G B (d0_mem_B1 b))

end DegreeOne

section DegreeTwo

variable [Semigroup G] [IsScalarTower G G B]

/-- **A `2`-cochain on `A` lying over the coboundary of a continuous `1`-cochain on `B` along an
injective equivariant map is a continuous `2`-cocycle**: the case `z = d¹ e` of
`TauCeti.ContCohomology.mem_Z2_of_injective_comp_mem_Z2`. -/
theorem mem_Z2_of_injective_comp_eq_d1 [ContinuousMul G] (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (a : A), φ (g • a) = g • φ a) {e : G → B} (hc : Continuous e)
    {a : G × G → A} (hae : ∀ g h : G, φ (a (g, h)) = g • e h - e (g * h) + e g) :
    a ∈ Z2 G A :=
  mem_Z2_of_injective_comp_mem_Z2 hφ heq (z := d1 G B e)
    (fun p => (hae p.1 p.2).trans (d1_apply e p.1 p.2).symm)
    (B2_le_Z2 G B (mem_B2_iff.2 ⟨e, hc, rfl⟩))

end DegreeTwo

end InjectiveDescent
end ContCohomology
end TauCeti
namespace TauCeti.ContCohomology

universe u vA vB vC vN w

/-! ### Cochain lifting

The canonical set-theoretic lift of a cochain along a surjection, from which the connecting maps
below are built. Its continuity is `TauCeti.exists_continuous_lift`'s argument. -/

section Lift

variable {X : Type w} {B : Type vB} {C : Type vC} {p : B → C}

/-- The canonical lift of a cochain along a surjection: compose it with `Function.surjInv`. -/
private noncomputable def liftCochain (hp : Function.Surjective p) (f : X → C) : X → B :=
  fun x => Function.surjInv hp (f x)

/-- The canonical lift lies over the cochain it lifts. Not a `simp` lemma: the head of its
left-hand side is the variable `p`. -/
private theorem apply_liftCochain (hp : Function.Surjective p) (f : X → C) (x : X) :
    p (liftCochain hp f x) = f x := Function.surjInv_eq hp (f x)

variable [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C] [DiscreteTopology C]

/-- The canonical lift of a continuous cochain is continuous, the target being discrete. -/
private theorem continuous_liftCochain (hp : Function.Surjective p) {f : X → C}
    (hf : Continuous f) : Continuous (liftCochain hp f) :=
  (continuous_of_discreteTopology (f := Function.surjInv hp)).comp hf

end Lift
namespace DiscreteShortExact

section Basic

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)
@[simp]
theorem inclDistribMulActionHom_apply (a : A) : S.inclDistribMulActionHom a = S.incl a := (rfl)

@[simp]
theorem projDistribMulActionHom_apply (b : B) : S.projDistribMulActionHom b = S.proj b := (rfl)

/-- The additive homomorphism underlying the bundled inclusion is `incl`. -/
@[simp]
theorem coe_addMonoidHom_inclDistribMulActionHom :
    (S.inclDistribMulActionHom : A →+ B) = S.incl := (rfl)

/-- The additive homomorphism underlying the bundled projection is `proj`. -/
@[simp]
theorem coe_addMonoidHom_projDistribMulActionHom :
    (S.projDistribMulActionHom : B →+ C) = S.proj := (rfl)

/-- The bundled inclusion is injective, as `incl` is. -/
theorem inclDistribMulActionHom_injective : Function.Injective S.inclDistribMulActionHom :=
  S.incl_injective

/-- The bundled projection is surjective, as `proj` is. -/
theorem projDistribMulActionHom_surjective : Function.Surjective S.projDistribMulActionHom :=
  S.proj_surjective

/-- An element of `B` killed by the projection comes from `A`. -/
theorem exists_incl_eq {b : B} (hb : S.proj b = 0) : ∃ a : A, S.incl a = b := S.exact b |>.1 hb
end Basic
section Dual

variable {G : Type u} [Group G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)
  (N : Type vN) [AddCommGroup N] [DistribMulAction G N]
def dual (hsurj : Function.Surjective (InternalHom.precomp G S.inclDistribMulActionHom (N := N))) :
    DiscreteShortExact G (InternalHom G C N) (InternalHom G B N) (InternalHom G A N) where
  incl := (InternalHom.precomp G S.projDistribMulActionHom).toAddMonoidHom
  proj := (InternalHom.precomp G S.inclDistribMulActionHom).toAddMonoidHom
  incl_equivariant g φ := map_smul (InternalHom.precomp G S.projDistribMulActionHom) g φ
  proj_equivariant g φ := map_smul (InternalHom.precomp G S.inclDistribMulActionHom) g φ
  incl_injective := InternalHom.precomp_injective S.proj_surjective
  proj_surjective := hsurj
  exact := InternalHom.exact_precomp S.inclDistribMulActionHom S.projDistribMulActionHom
    S.proj_surjective S.exact
variable (hsurj : Function.Surjective (InternalHom.precomp G S.inclDistribMulActionHom (N := N)))

@[simp]
theorem dual_incl : (S.dual N hsurj).incl =
    (InternalHom.precomp G S.projDistribMulActionHom (N := N)).toAddMonoidHom :=
  (rfl)

@[simp]
theorem dual_proj : (S.dual N hsurj).proj =
    (InternalHom.precomp G S.inclDistribMulActionHom (N := N)).toAddMonoidHom :=
  (rfl)
theorem dual_inclDistribMulActionHom :
    (S.dual N hsurj).inclDistribMulActionHom = InternalHom.precomp G S.projDistribMulActionHom :=
  DistribMulActionHom.ext fun _ => rfl

/-- The equivariant projection of the dual sequence is precomposition with the equivariant inclusion
of the original sequence. -/
@[simp]
theorem dual_projDistribMulActionHom :
    (S.dual N hsurj).projDistribMulActionHom = InternalHom.precomp G S.inclDistribMulActionHom :=
  DistribMulActionHom.ext fun _ => rfl

end Dual
section Retract

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The retraction of the inclusion onto its image. It is a left inverse of `S.incl` everywhere
(`retract_incl`) and a right inverse of it on the kernel of `S.proj` (`incl_retract`), which is
the only place its value is used: it is what turns a cochain into `B` killed by the projection
into a cochain into `A`. -/
private noncomputable def retract : B → A := Function.invFun S.incl

@[simp]
private theorem retract_incl (a : A) : S.retract (S.incl a) = a :=
  Function.leftInverse_invFun S.incl_injective a

/-- On the kernel of the projection the retraction is a genuine section of the inclusion. -/
private theorem incl_retract {b : B} (hb : S.proj b = 0) : S.incl (S.retract b) = b :=
  Function.invFun_eq (S.exists_incl_eq hb)

@[simp]
private theorem retract_zero : S.retract (0 : B) = 0 := by
  simpa using S.retract_incl 0

end Retract

section Cochains

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C) {X : Type w}

variable [TopologicalSpace X]

/-- A continuous cochain into `B` killed by the projection comes from a continuous cochain into
`A`, obtained by retracting the cochain pointwise. -/
theorem exists_continuous_incl_comp_eq {φ : X → B} (hφ : Continuous φ)
    (hzero : ∀ x, S.proj (φ x) = 0) : ∃ a : X → A, Continuous a ∧ ∀ x, S.incl (a x) = φ x :=
  ⟨fun x => S.retract (φ x), (continuous_of_discreteTopology (f := S.retract)).comp hφ,
    fun x => S.incl_retract (hzero x)⟩

variable (X) in
/-- Exactness of `0 → C¹(X, A) → C¹(X, B) → C¹(X, C) → 0` at the middle node: a continuous cochain
into `B` is killed by the projection exactly when it is the image of a continuous cochain into
`A`. Taking `X = G` this is degree `1`, and taking `X = G × G` it is degree `2`. -/
theorem C1_map_incl_eq_inf_ker :
    AddSubgroup.map (S.incl.compLeft X) (C1 X A) = C1 X B ⊓ (S.proj.compLeft X).ker := by
  ext f
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact AddSubgroup.mem_inf.2 ⟨mem_C1_iff.2
      ((continuous_of_discreteTopology (f := S.incl)).comp (mem_C1_iff.1 ha)),
      AddMonoidHom.mem_ker.2 (funext fun x => S.proj_incl (a x))⟩
  · intro hf
    obtain ⟨hcont, hker⟩ := AddSubgroup.mem_inf.1 hf
    obtain ⟨a, ha, hincl⟩ := S.exists_continuous_incl_comp_eq (mem_C1_iff.1 hcont)
      fun x => congrFun (AddMonoidHom.mem_ker.1 hker) x
    exact ⟨a, mem_C1_iff.2 ha, funext hincl⟩

variable (X) in
/-- Exactness of `C¹(X, B) → C¹(X, C) → 0` at the right node: every continuous cochain into `C`
lifts, by `TauCeti.exists_continuous_lift`. -/
theorem C1_map_proj_eq_C1 : AddSubgroup.map (S.proj.compLeft X) (C1 X B) = C1 X C := by
  ext f
  refine ⟨?_, fun hf => ?_⟩
  · rintro ⟨e, he, rfl⟩
    exact mem_C1_iff.2
      ((continuous_of_discreteTopology (f := S.proj)).comp (mem_C1_iff.1 he))
  · obtain ⟨e, he, hef⟩ := exists_continuous_lift S.proj_surjective (mem_C1_iff.1 hf)
    exact ⟨e, mem_C1_iff.2 he, funext hef⟩

end Cochains

section LowDegreeCochains

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- Exactness of `0 → C²(G, A) → C²(G, B) → C²(G, C) → 0` in the middle: the degree-`2` instance
of `TauCeti.ContCohomology.DiscreteShortExact.C1_map_incl_eq_inf_ker`, at `X = G × G`. -/
theorem C2_map_incl_eq_inf_ker :
    AddSubgroup.map (S.incl.compLeft (G × G)) (C2 G A) =
      C2 G B ⊓ (S.proj.compLeft (G × G)).ker := by
  simp only [C2_eq_C1]
  exact S.C1_map_incl_eq_inf_ker (G × G)

/-- Exactness of `0 → C²(G, A) → C²(G, B) → C²(G, C) → 0` on the right: the degree-`2` instance of
`TauCeti.ContCohomology.DiscreteShortExact.C1_map_proj_eq_C1`, at `X = G × G`. -/
theorem C2_map_proj_eq_C2 : AddSubgroup.map (S.proj.compLeft (G × G)) (C2 G B) = C2 G C := by
  simp only [C2_eq_C1]
  exact S.C1_map_proj_eq_C1 (G × G)

end LowDegreeCochains

section Delta0Cochain

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The `1`-cochain attached to an element `b : B` whose image in `C` is invariant: the retraction
of `d⁰ b`, which is killed by the projection exactly because that image is invariant. -/
private noncomputable def delta0Cochain (b : B) : G → A := fun g => S.retract (d0 G B b g)

/-- The value of the cochain representing `δ⁰` at a chosen preimage. -/
@[simp]
private theorem delta0Cochain_apply (b : B) (g : G) :
    S.delta0Cochain b g = S.retract (d0 G B b g) := (rfl)

variable {S}

/-- If the image of `b` in `C` is `G`-invariant then its coboundary `d⁰ b` is killed by the
projection, hence — the sequence being exact in the middle — comes from `A`. -/
theorem proj_d0_eq_zero {b : B} (hb : S.proj b ∈ H0 G C) (g : G) : S.proj (d0 G B b g) = 0 := by
  rw [map_d0_apply S.proj S.proj_equivariant, d0_apply,
    (FixedPoints.mem_addSubgroup G C (S.proj b)).1 hb g, sub_self]

/-- The image in `B` of the cochain representing `δ⁰` is `d⁰ b`. -/
private theorem incl_delta0Cochain {b : B} (hb : S.proj b ∈ H0 G C) (g : G) :
    S.incl (S.delta0Cochain b g) = g • b - b := by
  rw [S.delta0Cochain_apply, S.incl_retract (proj_d0_eq_zero hb g), d0_apply]

/-- The sum of two elements with invariant image again has invariant image. -/
private theorem proj_add_mem_H0 {b b' : B} (hb : S.proj b ∈ H0 G C) (hb' : S.proj b' ∈ H0 G C) :
    S.proj (b + b') ∈ H0 G C := by
  rw [map_add]
  exact add_mem hb hb'

/-- The cochain of a sum of preimages is the sum of their cochains. -/
private theorem delta0Cochain_add {b b' : B} (hb : S.proj b ∈ H0 G C)
    (hb' : S.proj b' ∈ H0 G C) :
    S.delta0Cochain (b + b') = S.delta0Cochain b + S.delta0Cochain b' := by
  refine funext fun g => S.incl_injective ?_
  rw [incl_delta0Cochain (proj_add_mem_H0 hb hb'), Pi.add_apply, map_add,
    incl_delta0Cochain hb, incl_delta0Cochain hb', smul_add]
  abel

variable (S) in
/-- The chosen preimage of an invariant of `C` has invariant image, tautologically. -/
private theorem proj_surjInv_mem_H0 (c : H0 G C) :
    S.proj (Function.surjInv S.proj_surjective (c : C)) ∈ H0 G C := by
  rw [Function.surjInv_eq S.proj_surjective]
  exact c.property

end Delta0Cochain

section Delta0

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
    [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  {S : DiscreteShortExact G A B C}

/-- The cochain attached to a preimage of an invariant is a continuous `1`-cocycle. -/
private theorem delta0Cochain_mem_Z1 {b : B} (hb : S.proj b ∈ H0 G C) :
    S.delta0Cochain b ∈ Z1 G A :=
  mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant (incl_delta0Cochain hb)

variable [ContinuousSMul G A]

variable (S) in
/-- The class in `H¹(G, A)` of the cochain attached to a chosen preimage. The public connecting
map is this class at the preimage `Function.surjInv S.proj_surjective`; the choice does not matter
by `TauCeti.ContCohomology.DiscreteShortExact.delta0Class_congr`. -/
private noncomputable def delta0Class (b : B) (hb : S.proj b ∈ H0 G C) : H1 G A :=
  H1pi G A ⟨S.delta0Cochain b, delta0Cochain_mem_Z1 hb⟩

/-- The class attached to a preimage is represented by its `δ⁰` cochain. -/
@[simp]
private theorem delta0Class_def (b : B) (hb : S.proj b ∈ H0 G C) :
    S.delta0Class b hb = H1pi G A ⟨S.delta0Cochain b, delta0Cochain_mem_Z1 hb⟩ := (rfl)

/-- Two preimages of the same invariant of `C` give the same class: their difference comes from
`A`, and the two cochains differ by its coboundary. -/
private theorem delta0Class_congr {b b' : B} (hb : S.proj b ∈ H0 G C)
    (hb' : S.proj b' ∈ H0 G C) (h : S.proj b = S.proj b') :
    S.delta0Class b hb = S.delta0Class b' hb' := by
  obtain ⟨a₀, ha₀⟩ := S.exists_incl_eq (b := b' - b) (by rw [map_sub, h, sub_self])
  refine H1pi_eq_iff.2 (mem_B1_iff.2 ⟨-a₀, fun g => S.incl_injective ?_⟩)
  have h₁ : S.incl (S.delta0Cochain b g) = g • b - b := incl_delta0Cochain hb g
  have h₂ : S.incl (S.delta0Cochain b' g) = g • b' - b' := incl_delta0Cochain hb' g
  simp only [Pi.sub_apply]
  rw [map_sub, S.incl_equivariant, map_neg, ha₀, map_sub, h₁, h₂, smul_neg, smul_sub]
  abel

/-- The class attached to a sum of preimages is the sum of the classes. -/
private theorem delta0Class_add {b b' : B} (hb : S.proj b ∈ H0 G C)
    (hb' : S.proj b' ∈ H0 G C) :
    S.delta0Class (b + b') (proj_add_mem_H0 hb hb') =
      S.delta0Class b hb + S.delta0Class b' hb' := by
  rw [delta0Class_def, delta0Class_def, delta0Class_def, ← map_add]
  exact congrArg (H1pi G A) (Subtype.ext (delta0Cochain_add hb hb'))

variable (S)

/-- **The connecting homomorphism `δ⁰ : H⁰(G, C) → H¹(G, A)`.** Choose a preimage in `B` of an
invariant of `C` and take the class of the retraction of its coboundary. -/
noncomputable def explicitDelta0 : H0 G C →+ H1 G A :=
  AddMonoidHom.mk' (fun c => S.delta0Class _ (S.proj_surjInv_mem_H0 c)) fun c c' => by
    rw [← delta0Class_add (S.proj_surjInv_mem_H0 c) (S.proj_surjInv_mem_H0 c')]
    exact delta0Class_congr _ (proj_add_mem_H0 (S.proj_surjInv_mem_H0 c)
      (S.proj_surjInv_mem_H0 c')) (by
      rw [Function.surjInv_eq S.proj_surjective, map_add, Function.surjInv_eq S.proj_surjective,
        Function.surjInv_eq S.proj_surjective, AddSubgroup.coe_add])

/-- **`δ⁰` on representatives.** For *any* preimage `b` of an invariant `c` and any `a : G → A`
with `incl ∘ a = d⁰ b`, `a` is a continuous `1`-cocycle
(`TauCeti.ContCohomology.mem_Z1_of_injective_comp_eq_d0` at the inclusion) and its class is `δ⁰ c`.
This mirrors the shape of Mathlib's discrete `groupCohomology.δ₀_apply`. -/
theorem explicitDelta0_apply (c : H0 G C) {b : B} (hb : S.proj b = (c : C)) {a : G → A}
    (hab : ∀ g : G, S.incl (a g) = g • b - b) :
    S.explicitDelta0 c =
      H1pi G A ⟨a, mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant hab⟩ := by
  have hbinv : S.proj b ∈ H0 G C := by
    rw [hb]
    exact c.property
  have hcochain : a = S.delta0Cochain b :=
    funext fun g => S.incl_injective (by rw [hab, incl_delta0Cochain hbinv])
  rw [explicitDelta0, AddMonoidHom.mk'_apply,
    delta0Class_congr (S.proj_surjInv_mem_H0 c) hbinv
      (by rw [Function.surjInv_eq S.proj_surjective, hb]), delta0Class_def]
  exact congrArg (H1pi G A) (Subtype.ext hcochain.symm)

end Delta0

section Delta1Cochain

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The `2`-cochain attached to a lift `e : G → B` of a `1`-cocycle on `C`: the retraction of
`d¹ e`, which is killed by the projection exactly because the cocycle is one. -/
private noncomputable def delta1Cochain (e : G → B) : G × G → A := fun p => S.retract (d1 G B e p)

/-- The value of the cochain representing `δ¹` at a chosen lift. -/
@[simp]
private theorem delta1Cochain_apply (e : G → B) (p : G × G) :
    S.delta1Cochain e p = S.retract (d1 G B e p) := (rfl)

variable {S}

/-- If `e` lies over a `1`-cocycle `f` on `C` then its coboundary `d¹ e` is killed by the
projection, hence — the sequence being exact in the middle — comes from `A`. -/
theorem proj_d1_eq_zero {e : G → B} {f : G → C} (he : ∀ g, S.proj (e g) = f g)
    (hf : groupCohomology.IsCocycle₁ f) (p : G × G) : S.proj (d1 G B e p) = 0 := by
  obtain ⟨g, h⟩ := p
  rw [map_d1_apply S.proj S.proj_equivariant]
  simp only [he]
  exact congrFun (d1_apply_eq_zero_iff.2 hf) (g, h)

/-- The image in `B` of the cochain representing `δ¹` is `d¹ e`. -/
private theorem incl_delta1Cochain {e : G → B} {f : G → C} (he : ∀ g, S.proj (e g) = f g)
    (hf : groupCohomology.IsCocycle₁ f) (p : G × G) :
    S.incl (S.delta1Cochain e p) = d1 G B e p := by
  rw [S.delta1Cochain_apply, S.incl_retract (proj_d1_eq_zero he hf p)]

/-- The sum of two lifts of `1`-cocycles again lies over a `1`-cocycle. -/
private theorem isCocycle₁_proj_add {e e' : G → B}
    (hf : groupCohomology.IsCocycle₁ fun g => S.proj (e g))
    (hf' : groupCohomology.IsCocycle₁ fun g => S.proj (e' g)) :
    groupCohomology.IsCocycle₁ fun g => S.proj ((e + e') g) := by
  intro g h
  simp only [Pi.add_apply, map_add, hf g h, hf' g h, smul_add]
  abel

end Delta1Cochain

section Delta1Lift

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  {S : DiscreteShortExact G A B C}

/-- The canonical lift of a continuous `1`-cocycle on `C` is continuous. -/
private theorem continuous_liftCochain_coe (f : Z1 G C) :
    Continuous (liftCochain S.proj_surjective (f : G → C)) :=
  continuous_liftCochain S.proj_surjective (mem_Z1_iff.1 f.property).1

/-- The projection of the canonical lift of a continuous `1`-cocycle on `C` is a `1`-cocycle: by
`apply_liftCochain` it is the cocycle itself. -/
private theorem isCocycle₁_proj_liftCochain (f : Z1 G C) :
    groupCohomology.IsCocycle₁ fun g =>
      S.proj (liftCochain S.proj_surjective (f : G → C) g) := by
  simpa only [apply_liftCochain S.proj_surjective] using (mem_Z1_iff.1 f.property).2

end Delta1Lift

section Delta1

variable {G : Type u} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
    [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  {S : DiscreteShortExact G A B C}

/-- The cochain attached to a lift of a continuous `1`-cocycle is a continuous `2`-cocycle. -/
private theorem delta1Cochain_mem_Z2 {e : G → B} (hc : Continuous e) {f : G → C}
    (he : ∀ g, S.proj (e g) = f g) (hf : groupCohomology.IsCocycle₁ f) :
    S.delta1Cochain e ∈ Z2 G A :=
  mem_Z2_of_injective_comp_eq_d1 S.incl_injective S.incl_equivariant hc fun g h => by
    rw [incl_delta1Cochain he hf, d1_apply]

variable [ContinuousSMul G A]

variable (S) in
/-- The class in `H²(G, A)` of the cochain attached to a chosen continuous lift of a continuous
`1`-cocycle on `C`. The choice of lift does not matter, by
`TauCeti.ContCohomology.DiscreteShortExact.delta1Class_congr`. -/
private noncomputable def delta1Class {e : G → B} (hc : Continuous e)
    (hf : groupCohomology.IsCocycle₁ fun g => S.proj (e g)) : H2 G A :=
  H2pi G A ⟨S.delta1Cochain e, delta1Cochain_mem_Z2 hc (fun _ => rfl) hf⟩

/-- The class attached to a lift is represented by its `δ¹` cochain. -/
private theorem delta1Class_def {e : G → B} (hc : Continuous e)
    (hf : groupCohomology.IsCocycle₁ fun g => S.proj (e g)) :
    S.delta1Class hc hf =
      H2pi G A ⟨S.delta1Cochain e, delta1Cochain_mem_Z2 hc (fun _ => rfl) hf⟩ := (rfl)

/-- Two continuous lifts of the same continuous `1`-cocycle give the same class: their difference
is the image of a continuous `1`-cochain on `A`, and the two `2`-cochains differ by its
coboundary. -/
private theorem delta1Class_congr {e e' : G → B} (hc : Continuous e) (hc' : Continuous e')
    (hf : groupCohomology.IsCocycle₁ fun g => S.proj (e g))
    (hf' : groupCohomology.IsCocycle₁ fun g => S.proj (e' g))
    (hproj : (fun g => S.proj (e g)) = fun g => S.proj (e' g)) :
    S.delta1Class hc hf = S.delta1Class hc' hf' := by
  have hzero : ∀ g : G, S.proj (e' g - e g) = 0 := fun g => by
    rw [map_sub, ← congrFun hproj g, sub_self]
  obtain ⟨u, hu, hincl⟩ :=
    S.exists_continuous_incl_comp_eq (hc'.sub hc) hzero
  have hne : (fun x => S.incl ((-u) x)) = e - e' := by
    funext x
    simp only [Pi.neg_apply, map_neg, hincl, Pi.sub_apply]
    abel
  refine H2pi_eq_iff.2 (mem_B2_iff.2 ⟨-u, hu.neg, funext fun p => ?_⟩)
  obtain ⟨g, h⟩ := p
  refine S.incl_injective ?_
  rw [Pi.sub_apply, map_sub S.incl, incl_delta1Cochain (fun _ => rfl) hf,
    incl_delta1Cochain (fun _ => rfl) hf', map_d1_apply S.incl S.incl_equivariant, hne,
    map_sub (d1 G B), Pi.sub_apply]

/-- The class attached to a sum of lifts is the sum of the classes. -/
private theorem delta1Class_add {e e' : G → B} (hc : Continuous e) (hc' : Continuous e')
    (hf : groupCohomology.IsCocycle₁ fun g => S.proj (e g))
    (hf' : groupCohomology.IsCocycle₁ fun g => S.proj (e' g)) :
    S.delta1Class (hc.add hc') (isCocycle₁_proj_add hf hf') =
      S.delta1Class hc hf + S.delta1Class hc' hf' := by
  rw [delta1Class_def (hc.add hc') (isCocycle₁_proj_add hf hf'), delta1Class_def hc hf,
    delta1Class_def hc' hf', ← map_add]
  refine congrArg (H2pi G A) (Subtype.ext (funext fun p => S.incl_injective ?_))
  rw [incl_delta1Cochain (fun _ => rfl) (isCocycle₁_proj_add hf hf'), AddSubgroup.coe_add,
    Pi.add_apply, map_add S.incl, incl_delta1Cochain (fun _ => rfl) hf,
    incl_delta1Cochain (fun _ => rfl) hf']
  exact congrFun (map_add (d1 G B) e e') p

variable (S) in
/-- `δ¹` before descending to cohomology: the class in `H²(G, A)` attached to a continuous
`1`-cocycle on `C`, through its canonical lift. -/
private noncomputable def delta1Hom : Z1 G C →+ H2 G A :=
  AddMonoidHom.mk'
    (fun f => S.delta1Class (S.continuous_liftCochain_coe f) (S.isCocycle₁_proj_liftCochain f))
    fun f f' => by
      refine (delta1Class_congr _ ((S.continuous_liftCochain_coe f).add
        (S.continuous_liftCochain_coe f')) (S.isCocycle₁_proj_liftCochain (f + f'))
        (isCocycle₁_proj_add (S.isCocycle₁_proj_liftCochain f) (S.isCocycle₁_proj_liftCochain f'))
        (funext fun g => by
          rw [apply_liftCochain S.proj_surjective, Pi.add_apply, map_add,
            apply_liftCochain S.proj_surjective, apply_liftCochain S.proj_surjective,
            AddSubgroup.coe_add, Pi.add_apply])).trans ?_
      exact delta1Class_add _ _ (S.isCocycle₁_proj_liftCochain f) (S.isCocycle₁_proj_liftCochain f')

/-- Before descent to `H¹`, `δ¹` is the class of the cochain obtained from the canonical lift. -/
private theorem delta1Hom_apply (f : Z1 G C) :
    S.delta1Hom f =
      S.delta1Class (S.continuous_liftCochain_coe f) (S.isCocycle₁_proj_liftCochain f) := (rfl)

/-- Before descent to `H¹`, `δ¹` is the class of the cochain of *any* continuous lift. -/
private theorem delta1Hom_eq_of_lift (f : Z1 G C) {e : G → B} (hc : Continuous e)
    (he : ∀ g, S.proj (e g) = (f : G → C) g) :
    S.delta1Hom f =
      H2pi G A ⟨S.delta1Cochain e, delta1Cochain_mem_Z2 hc he (mem_Z1_iff.1 f.property).2⟩ := by
  have he' : groupCohomology.IsCocycle₁ fun g => S.proj (e g) := by
    simpa only [he] using (mem_Z1_iff.1 f.property).2
  have hproj : (fun g => S.proj (liftCochain S.proj_surjective (f : G → C) g)) =
      fun g => S.proj (e g) := funext fun g => by
    rw [apply_liftCochain S.proj_surjective, he]
  rw [delta1Hom_apply, delta1Class_congr _ hc (S.isCocycle₁_proj_liftCochain f) he' hproj,
    delta1Class_def]

/-- `δ¹` before descent to cohomology kills the `1`-coboundaries. -/
private theorem delta1Hom_eq_zero_of_mem_B1 (f : Z1 G C) (hf : (f : G → C) ∈ B1 G C) :
    S.delta1Hom f = 0 := by
  obtain ⟨c, hc⟩ := mem_B1_iff.1 hf
  obtain ⟨b, hpb⟩ := S.proj_surjective c
  have he : ∀ g : G, S.proj (d0 G B b g) = (f : G → C) g := fun g => by
    rw [map_d0_apply S.proj S.proj_equivariant, hpb, d0_apply, hc g]
  have hzero : S.delta1Cochain (d0 G B b) = 0 := funext fun p => by
    rw [delta1Cochain_apply, congrFun (d1_comp_d0_apply (G := G) b) p]
    exact S.retract_zero
  rw [delta1Hom_eq_of_lift f (continuous_d0_apply (G := G) b) he]
  exact (congrArg (H2pi G A) (Subtype.ext hzero)).trans (map_zero _)

variable [ContinuousSMul G C]

variable (S) in
/-- **The connecting homomorphism `δ¹ : H¹(G, C) → H²(G, A)`.** Lift a continuous `1`-cocycle on
`C` to a continuous `1`-cochain on `B` and take the class of the retraction of its `d¹`. -/
noncomputable def explicitDelta1 : H1 G C →+ H2 G A :=
  QuotientAddGroup.lift ((B1 G C).addSubgroupOf (Z1 G C)) S.delta1Hom fun f hf =>
    S.delta1Hom_eq_zero_of_mem_B1 f (AddSubgroup.mem_addSubgroupOf.1 hf)

/-- The quotient lift defining `explicitDelta1` computes to `delta1Hom` on a representative. -/
private theorem explicitDelta1_H1pi (f : Z1 G C) :
    S.explicitDelta1 (H1pi G C f) = S.delta1Hom f := by
  rw [explicitDelta1]
  exact QuotientAddGroup.lift_mk' _ _ f

variable (S) in
/-- **`δ¹` on representatives.** For *any* continuous lift `e` of a continuous `1`-cocycle `f` on
`C` and any `a : G × G → A` with `incl ∘ a = d¹ e`, `a` is a continuous `2`-cocycle
(`TauCeti.ContCohomology.mem_Z2_of_injective_comp_eq_d1` at the inclusion) and its class is `δ¹` of
the class of `f`. This mirrors the shape of Mathlib's discrete `groupCohomology.δ₁_apply`. -/
theorem explicitDelta1_apply (f : Z1 G C) {e : G → B} (hc : Continuous e)
    (he : ∀ g, S.proj (e g) = (f : G → C) g) {a : G × G → A}
    (hae : ∀ g h : G, S.incl (a (g, h)) = g • e h - e (g * h) + e g) :
    S.explicitDelta1 (H1pi G C f) = H2pi G A
      ⟨a, mem_Z2_of_injective_comp_eq_d1 S.incl_injective S.incl_equivariant hc hae⟩ := by
  have hcochain : a = S.delta1Cochain e := funext fun p => by
    obtain ⟨g, h⟩ := p
    exact S.incl_injective (((hae g h).trans (d1_apply e g h).symm).trans
      (incl_delta1Cochain he (mem_Z1_iff.1 f.property).2 (g, h)).symm)
  rw [explicitDelta1_H1pi, delta1Hom_eq_of_lift f hc he]
  exact congrArg (H2pi G A) (Subtype.ext hcochain.symm)

end Delta1

end DiscreteShortExact

end TauCeti.ContCohomology
namespace TauCeti.ContCohomology

universe u vA vB vC
section Representatives

variable (G : Type u) [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N]

/-- A coefficient map sends the class of `c` to the class of any cocycle lying under `c`. -/
private theorem explicitCoeff1_eq_of_apply (f : M →+[G] N) (hf : Continuous f)
    (c : Z1 G M) (d : Z1 G N) (h : ∀ g : G, (d : G → N) g = f ((c : G → M) g)) :
    explicitCoeff1 G M f hf (c : H1 G M) = (d : H1 G N) := by
  rw [explicitCoeff1_mk]
  refine congrArg (fun z : Z1 G N => (z : H1 G N)) (Subtype.ext (funext fun g => ?_))
  exact (cocyclesMap1_apply G M G N (ContinuousMonoidHom.id G) (f : M →+ N) hf
    (fun g m => f.map_smul g m) c g).trans (h g).symm

/-- The degree-`2` counterpart of `explicitCoeff1_eq_of_apply`. -/
private theorem explicitCoeff2_eq_of_apply [ContinuousMul G] (f : M →+[G] N) (hf : Continuous f)
    (c : Z2 G M) (d : Z2 G N)
    (h : ∀ p : G × G, (d : G × G → N) p = f ((c : G × G → M) p)) :
    explicitCoeff2 G M f hf (c : H2 G M) = (d : H2 G N) := by
  rw [explicitCoeff2_mk]
  refine congrArg (fun z : Z2 G N => (z : H2 G N)) (Subtype.ext (funext fun p => ?_))
  exact (cocyclesMap2_apply G M G N (ContinuousMonoidHom.id G) (f : M →+ N) hf
    (fun g m => f.map_smul g m) c p.1 p.2).trans (h p).symm

/-- A class dies under a coefficient map exactly when its image cochain is a coboundary. -/
private theorem explicitCoeff1_eq_zero_iff (f : M →+[G] N) (hf : Continuous f) (c : Z1 G M) :
    explicitCoeff1 G M f hf (c : H1 G M) = 0 ↔
      ∃ n : N, ∀ g : G, g • n - n = f ((c : G → M) g) := by
  rw [explicitCoeff1_mk, H1pi_eq_zero_iff]
  constructor
  · intro hmem
    obtain ⟨n, hn⟩ := mem_B1_iff.1 hmem
    exact ⟨n, fun g => (hn g).trans (cocyclesMap1_apply G M G N (ContinuousMonoidHom.id G)
      (f : M →+ N) hf (fun g m => f.map_smul g m) c g)⟩
  · rintro ⟨n, hn⟩
    exact mem_B1_iff.2 ⟨n, fun g => (hn g).trans (cocyclesMap1_apply G M G N
      (ContinuousMonoidHom.id G) (f : M →+ N) hf (fun g m => f.map_smul g m) c g).symm⟩

/-- The degree-`2` counterpart of `explicitCoeff1_eq_zero_iff`; the primitive is continuous, `B²`
being the image of the continuous `1`-cochains. -/
private theorem explicitCoeff2_eq_zero_iff [ContinuousMul G] (f : M →+[G] N) (hf : Continuous f)
    (c : Z2 G M) :
    explicitCoeff2 G M f hf (c : H2 G M) = 0 ↔
      ∃ u : G → N, Continuous u ∧
        ∀ g h : G, g • u h - u (g * h) + u g = f ((c : G × G → M) (g, h)) := by
  rw [explicitCoeff2_mk, H2pi_eq_zero_iff]
  constructor
  · intro hmem
    obtain ⟨u, hu, hcu⟩ := mem_B2_iff'.1 hmem
    exact ⟨u, hu, fun g h => (hcu g h).trans (cocyclesMap2_apply G M G N
      (ContinuousMonoidHom.id G) (f : M →+ N) hf (fun g m => f.map_smul g m) c g h)⟩
  · rintro ⟨u, hu, hcu⟩
    exact mem_B2_iff'.2 ⟨u, hu, fun g h => (hcu g h).trans (cocyclesMap2_apply G M G N
      (ContinuousMonoidHom.id G) (f : M →+ N) hf (fun g m => f.map_smul g m) c g h).symm⟩

end Representatives
namespace DiscreteShortExact
section DegreeOne

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
  (S : DiscreteShortExact G A B C)

omit [ContinuousSMul G C] in
/-- The image of the connecting map lies in the kernel of the coefficient inclusion: a
representative of `δ⁰ c` lies under the coboundary of a preimage of `c`. -/
private theorem range_delta0_le_ker_coeff1 :
    S.explicitDelta0.range ≤
      (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).ker := by
  rintro _ ⟨c, rfl⟩
  obtain ⟨b, hb⟩ := S.proj_surjective (c : C)
  have hbinv : S.proj b ∈ H0 G C := hb ▸ c.property
  obtain ⟨a, -, haincl⟩ :=
    S.exists_continuous_incl_comp_eq (continuous_d0_apply (G := G) b) (S.proj_d0_eq_zero hbinv)
  have hab : ∀ g : G, S.incl (a g) = g • b - b := fun g => (haincl g).trans (d0_apply b g)
  have hd0 : d0 G B b ∈ B1 G B := mem_B1_iff.2 ⟨b, fun g => (d0_apply b g).symm⟩
  refine AddMonoidHom.mem_ker.2 ?_
  rw [S.explicitDelta0_apply c hb hab,
    QuotientAddGroup.mk'_apply,
    explicitCoeff1_eq_of_apply G S.inclDistribMulActionHom continuous_of_discreteTopology
      ⟨a, mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant hab⟩
      ⟨d0 G B b, B1_le_Z1 G B hd0⟩
      fun g => by rw [inclDistribMulActionHom_apply, haincl g]]
  exact H1pi_eq_zero_iff.2 hd0

omit [ContinuousSMul G C] in
/-- A class killed by the coefficient inclusion is a value of the connecting map: a representative
`a` becomes the coboundary of some `b : B`, whose image in `C` is then invariant, and `δ⁰` of that
invariant is the class of `a`. -/
private theorem ker_coeff1_le_range_delta0 :
    (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).ker ≤
      S.explicitDelta0.range := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    intro hx
    obtain ⟨b, hb⟩ := (explicitCoeff1_eq_zero_iff G S.inclDistribMulActionHom
      continuous_of_discreteTopology a).1 (AddMonoidHom.mem_ker.1 hx)
    have hab : ∀ g : G, S.incl ((a : G → A) g) = g • b - b := fun g => by
      rw [← inclDistribMulActionHom_apply]
      exact (hb g).symm
    have hbinv : S.proj b ∈ H0 G C := (FixedPoints.mem_addSubgroup G C (S.proj b)).2 fun g => by
      have h := congrArg S.proj (hab g)
      rw [S.proj_incl, map_sub, S.proj_equivariant] at h
      exact sub_eq_zero.1 h.symm
    exact ⟨⟨S.proj b, hbinv⟩, by
      rw [S.explicitDelta0_apply ⟨S.proj b, hbinv⟩ rfl hab, QuotientAddGroup.mk'_apply]⟩

omit [ContinuousSMul G C] in
/-- **Exactness at `H¹(G, A)`**, the node where `δ⁰` lands. -/
theorem explicitLongExact_H1A :
    S.explicitDelta0.range =
      (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).ker :=
  le_antisymm S.range_delta0_le_ker_coeff1 S.ker_coeff1_le_range_delta0

/-- The composite `A → B → C` being zero, so is the composite of the two coefficient maps. -/
private theorem range_coeff1_le_ker_coeff1 :
    (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).range ≤
      (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).ker := by
  rintro _ ⟨x, rfl⟩
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    have hmem : (fun g => S.incl ((a : G → A) g)) ∈ Z1 G B :=
      mem_Z1_iff.2 ⟨continuous_of_discreteTopology.comp (mem_Z1_iff.1 a.property).1, fun g h => by
        simp only [(mem_Z1_iff.1 a.property).2 g h, map_add, S.incl_equivariant]⟩
    refine AddMonoidHom.mem_ker.2 ?_
    rw [explicitCoeff1_eq_of_apply G S.inclDistribMulActionHom continuous_of_discreteTopology a
        ⟨_, hmem⟩ (fun g => by rw [inclDistribMulActionHom_apply]),
      explicitCoeff1_eq_of_apply G S.projDistribMulActionHom continuous_of_discreteTopology
        ⟨_, hmem⟩ 0 fun g => by
          rw [ZeroMemClass.coe_zero, Pi.zero_apply, projDistribMulActionHom_apply]
          exact (S.proj_incl _).symm]
    exact map_zero (H1pi G C)

/-- A class killed by the projection has a representative lying in the image of `A`: correcting a
representative by the coboundary of a preimage of its primitive in `C` makes it vanish in `C`, and
what remains retracts to a continuous `1`-cocycle on `A`. -/
private theorem ker_coeff1_le_range_coeff1 :
    (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).ker ≤
      (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).range := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ e =>
    intro hx
    obtain ⟨c₀, hc₀⟩ := (explicitCoeff1_eq_zero_iff G S.projDistribMulActionHom
      continuous_of_discreteTopology e).1 (AddMonoidHom.mem_ker.1 hx)
    obtain ⟨b₀, hb₀⟩ := S.proj_surjective c₀
    have hd0 : d0 G B b₀ ∈ B1 G B := mem_B1_iff.2 ⟨b₀, fun g => (d0_apply b₀ g).symm⟩
    obtain ⟨e', hcoe⟩ : ∃ e' : Z1 G B, (e' : G → B) = (e : G → B) - d0 G B b₀ :=
      ⟨e - ⟨d0 G B b₀, B1_le_Z1 G B hd0⟩, by rw [AddSubgroup.coe_sub]⟩
    have hproj : ∀ g : G, S.proj ((e' : G → B) g) = 0 := fun g => by
      rw [hcoe, Pi.sub_apply, map_sub, d0_apply, map_sub, S.proj_equivariant, hb₀,
        ← projDistribMulActionHom_apply, ← hc₀ g, sub_self]
    obtain ⟨a, -, haincl⟩ := S.exists_continuous_incl_comp_eq (mem_Z1_iff.1 e'.property).1 hproj
    have ha_mem : a ∈ Z1 G A :=
      mem_Z1_of_injective_comp_mem_Z1 S.incl_injective S.incl_equivariant haincl e'.property
    refine ⟨(⟨a, ha_mem⟩ : Z1 G A), ?_⟩
    rw [explicitCoeff1_eq_of_apply G S.inclDistribMulActionHom continuous_of_discreteTopology
      ⟨a, ha_mem⟩ e'
      (fun g => by rw [inclDistribMulActionHom_apply, haincl g])]
    refine H1pi_eq_iff.2 ?_
    rw [hcoe, sub_sub_cancel_left]
    exact neg_mem hd0

/-- **Exactness at `H¹(G, B)`.** -/
theorem explicitLongExact_H1B :
    (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).range =
      (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).ker :=
  le_antisymm S.range_coeff1_le_ker_coeff1 S.ker_coeff1_le_range_coeff1

end DegreeOne

/-! ### The nodes touching degree two

Exactness at `H¹(G, C)`, where `δ¹` leaves, and at `H²(G, A)` and `H²(G, B)`. All three mention
`H²`, hence carry the continuous multiplication on `G` that makes `d¹` preserve continuity. -/

section DegreeTwo

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
  (S : DiscreteShortExact G A B C)

/-- A class coming from `H¹(G, B)` is killed by `δ¹`: it is represented by a cocycle on `C` that
lifts to a *cocycle* on `B`, so the `2`-cochain computing `δ¹` from that lift vanishes. -/
private theorem range_coeff1_le_ker_delta1 :
    (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).range ≤
      S.explicitDelta1.ker := by
  rintro _ ⟨x, rfl⟩
  induction x using QuotientAddGroup.induction_on with
  | _ e =>
    have hmem : (fun g => S.proj ((e : G → B) g)) ∈ Z1 G C :=
      mem_Z1_iff.2 ⟨continuous_of_discreteTopology.comp (mem_Z1_iff.1 e.property).1, fun g h => by
        simp only [(mem_Z1_iff.1 e.property).2 g h, map_add, S.proj_equivariant]⟩
    have hdelta : S.explicitDelta1 ((⟨_, hmem⟩ : Z1 G C) : H1 G C) =
        H2pi G A ⟨0, zero_mem (Z2 G A)⟩ :=
      S.explicitDelta1_apply ⟨_, hmem⟩ (mem_Z1_iff.1 e.property).1 (fun _ => rfl) fun g h => by
          rw [Pi.zero_apply, map_zero, (mem_Z1_iff.1 e.property).2 g h]
          abel
    refine AddMonoidHom.mem_ker.2 ?_
    rw [explicitCoeff1_eq_of_apply G S.projDistribMulActionHom continuous_of_discreteTopology e
        ⟨_, hmem⟩ (fun g => by rw [projDistribMulActionHom_apply]), hdelta]
    exact H2pi_eq_zero_iff.2 (zero_mem (B2 G A))

/-- A class killed by `δ¹` comes from `H¹(G, B)`: a continuous lift of a representative has a
`d¹` that is the coboundary of a continuous `1`-cochain on `A`, and subtracting that cochain turns
the lift into a cocycle. -/
private theorem ker_delta1_le_range_coeff1 :
    S.explicitDelta1.ker ≤
      (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).range := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    intro hx
    obtain ⟨e, hecont, hef⟩ := exists_continuous_lift S.proj_surjective (mem_Z1_iff.1 f.property).1
    obtain ⟨a, -, haincl⟩ := S.exists_continuous_incl_comp_eq (continuous_d1_apply hecont)
      (proj_d1_eq_zero hef (mem_Z1_iff.1 f.property).2)
    have hae : ∀ g h : G, S.incl (a (g, h)) = g • e h - e (g * h) + e g := fun g h =>
      (haincl (g, h)).trans (d1_apply e g h)
    have ha_mem : a ∈ Z2 G A :=
      mem_Z2_of_injective_comp_eq_d1 S.incl_injective S.incl_equivariant hecont hae
    have hdelta : S.explicitDelta1 (f : H1 G C) = H2pi G A ⟨a, ha_mem⟩ :=
      S.explicitDelta1_apply f hecont hef hae
    have hzero : ((⟨a, ha_mem⟩ : Z2 G A) : H2 G A) = 0 :=
      hdelta.symm.trans (AddMonoidHom.mem_ker.1 hx)
    have hcob : a ∈ B2 G A := H2pi_eq_zero_iff.1 hzero
    obtain ⟨u, hu, hcu⟩ := mem_B2_iff'.1 hcob
    -- Subtracting the image of the primitive `u` from the lift `e` makes it a cocycle.
    have hcocycle : ∀ g h : G, e (g * h) - S.incl (u (g * h)) =
        g • (e h - S.incl (u h)) + (e g - S.incl (u g)) := fun g h => by
      have heq : g • e h - e (g * h) + e g =
          g • S.incl (u h) - S.incl (u (g * h)) + S.incl (u g) := by
        rw [← hae g h, ← hcu g h, map_add, map_sub, S.incl_equivariant]
      have hgh : e (g * h) = g • e h + e g -
          (g • S.incl (u h) - S.incl (u (g * h)) + S.incl (u g)) := by
        rw [← heq]
        abel
      rw [hgh, smul_sub]
      abel
    have hmem : (fun g => e g - S.incl (u g)) ∈ Z1 G B :=
      mem_Z1_iff.2 ⟨hecont.sub (continuous_of_discreteTopology.comp hu), hcocycle⟩
    refine ⟨((⟨_, hmem⟩ : Z1 G B) : H1 G B), ?_⟩
    rw [explicitCoeff1_eq_of_apply G S.projDistribMulActionHom continuous_of_discreteTopology
      ⟨_, hmem⟩ f fun g => by
        rw [projDistribMulActionHom_apply, map_sub, S.proj_incl, sub_zero, hef g]]

/-- **Exactness at `H¹(G, C)`**, the node where `δ¹` leaves. -/
theorem explicitLongExact_H1C :
    (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).range =
      S.explicitDelta1.ker :=
  le_antisymm S.range_coeff1_le_ker_delta1 S.ker_delta1_le_range_coeff1
end DegreeTwo
end DiscreteShortExact
end TauCeti.ContCohomology
end
#check @TauCeti.ContCohomology.DiscreteShortExact.dual
#print axioms TauCeti.ContCohomology.DiscreteShortExact.dual
#check @TauCeti.ContCohomology.DiscreteShortExact.explicitDelta0
#print axioms TauCeti.ContCohomology.DiscreteShortExact.explicitDelta0
#check @TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1
#print axioms TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1
#check @TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1A
#print axioms TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1A
#check @TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1B
#print axioms TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1B
#check @TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1C
#print axioms TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1C

/- THIRD-PARTY NOTICE • MODIFIED SOURCE
This module includes material adapted for the historical Lean environment.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Licensed under Apache 2.0. See NOTICE, LICENSES/TauCeti-Apache-2.0.txt
and provenance.json for the affected source paths and changes.
-/
