import Exact17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

noncomputable section
namespace TauCeti
namespace InternalHom
section ZMod

variable (G : Type*) {n : ℕ} {A : Type*} [AddCommGroup A] [Module (ZMod n) A]
@[simp]
theorem zmodEquiv_apply (φ : InternalHom G (ZMod n) A) :
    zmodEquiv G φ = φ.toAddMonoidHom 1 :=
  (rfl)

@[simp]
theorem zmodEquiv_symm_apply (a : A) (x : ZMod n) :
    ((zmodEquiv G).symm a).toAddMonoidHom x = x • a :=
  (rfl)

section TrivialAction

variable {G} [Group G] [DistribMulAction G (ZMod n)] [DistribMulAction G A]
  (htriv : ∀ (g : G) (m : ZMod n), g • m = m)

include htriv

/-- For a trivial action on the source `ZMod n`, evaluation at `1` is `G`-equivariant for the
conjugation action on `InternalHom G (ZMod n) A` and any action on `A`: `(g • φ) 1 = g • φ 1`,
since `g⁻¹ • 1 = 1`. -/
theorem zmodEquiv_smul (g : G) (φ : InternalHom G (ZMod n) A) :
    zmodEquiv G (g • φ) = g • zmodEquiv G φ := by
  rw [zmodEquiv_apply, zmodEquiv_apply, toAddMonoidHom_smul, homAction_apply, htriv]

end TrivialAction

end ZMod

end InternalHom
end TauCeti
namespace TauCeti.ContCohomology

universe uG uH vA vB vC vA' vB' vC'

namespace DiscreteShortExact

section Naturality

variable {G : Type uG} [Monoid G] [TopologicalSpace G]
  {H : Type uH} [Monoid H] [TopologicalSpace H]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  {A' : Type vA'} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
    [DistribMulAction H A'] [ContinuousSMul H A']
  {B' : Type vB'} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
    [DistribMulAction H B'] [ContinuousSMul H B']
  {C' : Type vC'} [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C']
    [DistribMulAction H C']
  (S : DiscreteShortExact G A B C) (S' : DiscreteShortExact H A' B' C')
  (φ : H →ₜ* G) (fA : A →+ A') (fB : B →+ B') (fC : C →+ C')
theorem explicitDelta1_naturality [ContinuousMul G] [ContinuousMul H]
    [ContinuousSMul G C] [ContinuousSMul H C']
    (hfA : ∀ (h : H) (a : A), fA (φ h • a) = h • fA a)
    (hfB : ∀ (h : H) (b : B), fB (φ h • b) = h • fB b)
    (hfC : ∀ (h : H) (x : C), fC (φ h • x) = h • fC x)
    (hincl : ∀ a : A, fB (S.incl a) = S'.incl (fA a))
    (hproj : ∀ b : B, fC (S.proj b) = S'.proj (fB b))
    (x : H1 G C) :
    explicitMap2 G A H A' φ fA continuous_of_discreteTopology hfA (S.explicitDelta1 x) =
      S'.explicitDelta1
        (explicitMap1 G C H C' φ fC continuous_of_discreteTopology hfC x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    obtain ⟨e, hecont, he⟩ := exists_continuous_lift S.proj_surjective (mem_Z1_iff.1 f.property).1
    have hf1 : groupCohomology.IsCocycle₁ (f : G → C) := (mem_Z1_iff.1 f.property).2
    obtain ⟨a, -, hai⟩ := S.exists_continuous_incl_comp_eq (X := G × G)
      (continuous_d1_apply hecont) (proj_d1_eq_zero he hf1)
    have hai' : ∀ g h : G, S.incl (a (g, h)) = g • e h - e (g * h) + e g := fun g h => by
      rw [hai (g, h), d1_apply]
    -- The lift of the pushed-forward cocycle is the pushed-forward lift.
    have hecont' : Continuous fun h : H => fB (e (φ h)) :=
      continuous_of_discreteTopology.comp (hecont.comp φ.continuous)
    have hpush : ∀ h k : H, S'.incl (fA (a (φ h, φ k))) =
        h • fB (e (φ k)) - fB (e (φ (h * k))) + fB (e (φ h)) := fun h k => by
      rw [map_mul φ, ← hincl, hai' (φ h) (φ k), map_add, map_sub, hfB]
    have hleft := S.explicitDelta1_apply f hecont he hai'
    have hright := S'.explicitDelta1_apply
      (cocyclesMap1 G C H C' φ fC continuous_of_discreteTopology hfC f) hecont'
      (fun h => by rw [cocyclesMap1_apply, ← hproj, he])
      (a := fun p : H × H => fA (a (φ p.1, φ p.2))) hpush
    -- Both descriptions are stated against `H1pi`/`H2pi`, the goal against the quotient
    -- coercion; `mk'_apply` is the identification of the two spellings.
    simp only [QuotientAddGroup.mk'_apply] at hleft hright
    rw [hleft, explicitMap1_mk, hright, explicitMap2_mk]
    exact congrArg (fun z : Z2 H A' => (z : H2 H A')) (Subtype.ext (by ext ⟨h, k⟩; simp))

end Naturality
section CoefficientMaps

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  {A' : Type vA'} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
    [DistribMulAction G A'] [ContinuousSMul G A']
  {B' : Type vB'} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
    [DistribMulAction G B'] [ContinuousSMul G B']
  {C' : Type vC'} [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C']
    [DistribMulAction G C']
  (S : DiscreteShortExact G A B C) (S' : DiscreteShortExact G A' B' C')
  (fA : A →+[G] A') (fB : B →+[G] B') (fC : C →+[G] C')
theorem explicitDelta1_coeffMap [ContinuousMul G] [ContinuousSMul G C] [ContinuousSMul G C']
    (hincl : ∀ a : A, fB (S.incl a) = S'.incl (fA a))
    (hproj : ∀ b : B, fC (S.proj b) = S'.proj (fB b))
    (x : H1 G C) :
    explicitCoeff2 G A fA continuous_of_discreteTopology (S.explicitDelta1 x) =
      S'.explicitDelta1 (explicitCoeff1 G C fC continuous_of_discreteTopology x) := by
  rw [explicitCoeff2_eq_explicitMap2, explicitCoeff1_eq_explicitMap1]
  exact S.explicitDelta1_naturality S' (ContinuousMonoidHom.id G) (fA : A →+ A')
    (fB : B →+ B') (fC : C →+ C') (fun g a => fA.map_smul g a)
    (fun g b => fB.map_smul g b) (fun g y => fC.map_smul g y) hincl hproj x

end CoefficientMaps
end DiscreteShortExact
end TauCeti.ContCohomology
end


open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A B C : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C] [ContinuousSMul G C]
    (S : DiscreteShortExact G A B C)
theorem deltaLocallyZero (r : H →ₜ* G) (x : H1 G C) (z : localRestrictionOne r x=0) :
    localRestrictionTwo r (S.explicitDelta1 x)=0 := by
  letI := restrictAction A r
  letI := restrictAction B r
  letI := restrictAction C r
  letI : ContinuousSMul H A := ⟨(continuous_smul (M:=G) (X:=A)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  letI : ContinuousSMul H B := ⟨(continuous_smul (M:=G) (X:=B)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  letI : ContinuousSMul H C := ⟨(continuous_smul (M:=G) (X:=C)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let T : DiscreteShortExact H A B C := {
    incl := S.incl,proj := S.proj,incl_equivariant := fun g => S.incl_equivariant (r g),
    proj_equivariant := fun g => S.proj_equivariant (r g),incl_injective := S.incl_injective,
    proj_surjective := S.proj_surjective,exact := S.exact }
  have nat := S.explicitDelta1_naturality T r (AddMonoidHom.id A) (AddMonoidHom.id B) (AddMonoidHom.id C)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) x
  change localRestrictionTwo r (S.explicitDelta1 x)=T.explicitDelta1 (localRestrictionOne r x) at nat
  rw [nat,z,map_zero]

theorem liftCocyclePointwise (f : Z1 G C) (kill : S.explicitDelta1 (H1pi _ _ f)=0) :
    ∃ y : Z1 G B, ∀ g, S.proj (y.val g)=f.val g := by
  have mem : H1pi _ _ f ∈ S.explicitDelta1.ker := kill
  rw [← S.explicitLongExact_H1C] at mem
  obtain ⟨x,hx⟩ := mem
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective x
  change explicitCoeff1 G B S.projDistribMulActionHom _ (b : H1 G B)=(f : H1 G C) at hx
  rw [explicitCoeff1_mk,H1pi_eq_iff,mem_B1_iff] at hx
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := S.proj_surjective u
  let d : Z1 G B := ⟨d0 G B v,B1_le_Z1 (G:=G) (M:=B) ⟨v,rfl⟩⟩
  refine ⟨b-d,fun g => ?_⟩
  change S.proj (b.val g-(g • v-v))=f.val g
  have diff : g • u-u=S.proj (b.val g)-f.val g := hu g
  rw [map_sub,map_sub,S.proj_equivariant,hv,diff];abel

variable {B' C' : Type} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B'] [DistribMulAction G B'] [ContinuousSMul G B']
    [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C'] [DistribMulAction G C'] [ContinuousSMul G C']
    (T : DiscreteShortExact G A B' C') {J : Type} {L : J → Type} [∀ j, Group (L j)]
    [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
    (φ : ∀ j, L j →ₜ* G)
theorem liftFromConnectingSquare (b : B →+[G] B') (c : C →+[G] C')
    (left : ∀ a, b (S.incl a)=T.incl a) (right : ∀ y, c (S.proj y)=T.proj (b y))
    (f : Z1 G C) (loc : explicitCoeff1 G C c continuous_of_discreteTopology (H1pi _ _ f) ∈ shaOne φ C')
    (hasse : ∀ x : shaTwo φ A, x.val=0) : ∃ y : Z1 G B, ∀ g, S.proj (y.val g)=f.val g := by
  apply liftCocyclePointwise S
  have nat := S.explicitDelta1_coeffMap T (DistribMulActionHom.id G) b c left right (H1pi _ _ f)
  have ident : explicitCoeff2 G A (DistribMulActionHom.id G : A →+[G] A) continuous_of_discreteTopology = AddMonoidHom.id (H2 G A) := explicitMap2_id G A (fun _ _ => rfl)
  rw [ident,AddMonoidHom.id_apply] at nat
  rw [nat];apply hasse ⟨_,?_⟩
  apply AddSubgroup.mem_iInf.mpr
  intro j;exact deltaLocallyZero T (φ j) _ (AddSubgroup.mem_iInf.mp loc j)
end MasseyResearch




open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable {M W : Type} [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup W] [Finite W] [TopologicalSpace W]
    [DiscreteTopology W] [DistribMulAction G W] [ContinuousSMul G W]
    (E : DiscreteShortExact G (ZMod p) M W) (s : M →+ ZMod p)
    (split : ∀ r, s (E.incl r)=r)

def rowDualExact := E.dual (ZMod p) (by
  intro f
  exact ⟨InternalHom.of G (f.toAddMonoidHom.comp s), InternalHom.ext (AddMonoidHom.ext (fun t =>
    congrArg f.toAddMonoidHom (split t)))⟩)

def rowIdentity : H0 G (InternalHom G (ZMod p) (ZMod p)) :=
  ⟨InternalHom.of G (AddMonoidHom.id _),fun g => InternalHom.smul_eq_self_of_smul_eq_self
    (fun (_ : G) (_ : ZMod p) => rfl) (fun (_ : G) (_ : ZMod p) => rfl) g _⟩

variable (row : G → W →+ ZMod p) (action : ∀ g m, s (g • m)=s m+row g (E.proj m))
def rowGamma (g : G) : InternalHom G W (ZMod p) := InternalHom.of G {
  toFun w := -row g (g⁻¹ • w)
  map_zero' := by simp
  map_add' x y := by simp [smul_add,add_comm] }

include action in
theorem rowGammaCoboundary (g : G) :
    (rowDualExact E s split).incl (rowGamma row g) = g • InternalHom.of G s - InternalHom.of G s := by
  apply InternalHom.ext;apply AddMonoidHom.ext;intro m
  change -row g (g⁻¹ • E.proj m)=s (g⁻¹ • m)-s m
  have eq := action g (g⁻¹ • m)
  rw [smul_inv_smul,E.proj_equivariant] at eq
  rw [eq];abel

def rowGammaCocycle : Z1 G (InternalHom G W (ZMod p)) :=
  ⟨rowGamma row,mem_Z1_of_injective_comp_eq_d0 (rowDualExact E s split).incl_injective
    (rowDualExact E s split).incl_equivariant (rowGammaCoboundary E s split row action)⟩

theorem rowConnectingClass :
    (rowDualExact E s split).explicitDelta0 (rowIdentity (G:=G) (p:=p)) =
    H1pi G _ (rowGammaCocycle E s split row action) := by
  apply (rowDualExact E s split).explicitDelta0_apply (b:=InternalHom.of G s)
  · exact InternalHom.ext (AddMonoidHom.ext split)
  · exact rowGammaCoboundary E s split row action
end
end MasseyResearch
namespace MasseyResearch
open TauCeti TauCeti.ContCohomology
variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
def locallyPrincipal {G L : Type} [Group G] [DistribMulAction G A] (c : G → A) (φ : L → G) :=
  ∃ a : A, ∀ g, c (φ g) = φ g • a-a
variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [DistribMulAction G A] [ContinuousSMul G A]
theorem restrictedClassZero (r : L →ₜ* G) (f : Z1 G A) :
    localRestrictionOne r (H1pi G A f)=0 ↔ locallyPrincipal f.val r := by
  letI := restrictAction A r
  letI : ContinuousSMul L A := ⟨(continuous_smul (M:=G) (X:=A)).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  change localRestrictionOne r (f : H1 G A)=0 ↔ _
  rw [localRestrictionOne,explicitMap1_mk,H1pi_eq_zero_iff,mem_B1_iff]
  exact exists_congr (fun a => forall_congr' (fun g => eq_comm))
end MasseyResearch

open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : Type} [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X] [DistribMulAction G X] [ContinuousSMul G X]
    [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] [DistribMulAction G Y] [ContinuousSMul G Y]
    [AddCommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z] [DistribMulAction G Z] [ContinuousSMul G Z]
    (S : DiscreteShortExact G X Y Z) (u : Y) (gen : ∀ z : Z, ∃ n : ℕ, z=n • S.proj u)
    (γ : Z1 G X) (boundary : ∀ g, S.incl (γ.val g)=g • u-u)
    {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
variable {J : Type} {H : J → Type} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)] [∀ j, IsTopologicalGroup (H j)]
    (φ : ∀ j, H j →ₜ* G)
include gen boundary in
theorem preimageLocallyMultiple (r : L →ₜ* G) (x : H1 G X)
    (loc : localRestrictionOne r (explicitCoeff1 G _ S.inclDistribMulActionHom continuous_of_discreteTopology x)=0) :
    ∃ n : ℕ, localRestrictionOne r x=n • localRestrictionOne r (H1pi G X γ) := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [explicitCoeff1_mk] at loc
  obtain ⟨v,hv⟩ := (restrictedClassZero r _).mp loc
  obtain ⟨n,hn⟩ := gen (S.proj v)
  have hz : S.proj (v-n • u)=0 := by rw [map_sub,map_nsmul,hn,sub_self]
  obtain ⟨w,hw⟩ := (S.exact _).mp hz
  refine ⟨n,sub_eq_zero.mp ?_⟩
  rw [← map_nsmul,← map_sub]
  change localRestrictionOne r ((f-n • γ : Z1 G X) : H1 G X)=0
  apply (restrictedClassZero r _).mpr
  refine ⟨w,fun g => S.incl_injective ?_⟩
  change S.incl (f.val (r g)-n • γ.val (r g))=S.incl (r g • w-w)
  rw [map_sub,map_nsmul,boundary,map_sub,S.incl_equivariant,hw]
  simp only [nsmul_sub,smul_sub,smul_comm (r g) n]
  have ev : S.incl (f.val (r g))=r g • v-v := hv g
  rw [ev];abel

include gen boundary in
theorem dualShaOntoFromLocalLines
    (hasse : ∀ z : shaOne φ Z, z.val=0)
    (reduce : ∀ x : H1 G X, (∀ j, ∃ n : ℕ, localRestrictionOne (φ j) x=n • localRestrictionOne (φ j) (H1pi G X γ)) →
      ∃ n : ℕ, x-n • H1pi G X γ ∈ shaOne φ X) :
    Function.Surjective (pushShaOne φ S.inclDistribMulActionHom) := by
  let i := explicitCoeff1 G _ S.inclDistribMulActionHom continuous_of_discreteTopology
  intro y
  have zero : y.val ∈ (explicitCoeff1 G _ S.projDistribMulActionHom continuous_of_discreteTopology).ker :=
    hasse (pushShaOne φ S.projDistribMulActionHom y)
  rw [← S.explicitLongExact_H1B] at zero
  obtain ⟨x,hx⟩ := zero
  have eq : i x=y.val := hx
  obtain ⟨n,hn⟩ := reduce x (fun j => preimageLocallyMultiple S u gen γ boundary (φ j) x (by
    change localRestrictionOne (φ j) (i x)=0;rw [eq];exact AddSubgroup.mem_iInf.mp y.property j))
  have kill : i (H1pi G X γ)=0 := by
    change explicitCoeff1 G X S.inclDistribMulActionHom _ (γ : H1 G X)=0
    rw [explicitCoeff1_mk,H1pi_eq_zero_iff,mem_B1_iff]
    exact ⟨u,fun g => (boundary g).symm⟩
  refine ⟨⟨_,hn⟩,Subtype.ext ?_⟩
  change i (x-n • H1pi G X γ)=y.val
  rw [map_sub,map_nsmul,kill,nsmul_zero,sub_zero,eq]
end
end MasseyResearch




open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable {A B C : Type} [AddCommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [Finite B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B] [Module (ZMod p) B]
    [AddCommGroup C] [Finite C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C] [ContinuousSMul G C]
def prefixDual (S : DiscreteShortExact G A B C) := S.dual (ZMod p) (InternalHom.precomp_surjective
  (p:=p) (fun x => by rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]) S.inclDistribMulActionHom_injective)

variable {n : ℕ} {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ) (hn : 3≤n)
theorem prefixProjectionSquare (x : BlockSpace D (prefixM n hn)) :
    (sequenceZN D hn).proj ((sequenceMN D hn).incl x)=(sequenceWQ D hn).incl ((sequenceZM D hn).proj x) := by
  funext j
  change (if h : j.val∈(prefixM n hn).indices then x ⟨j.val,h⟩ else 0)=
    (if h : j.val∈(quotientM n hn).indices then x ⟨j.val,_⟩ else 0)
  have pos := (Finset.mem_Ioo.mp j.property).1
  split_ifs with a b b
  · rfl
  · exact (b (Finset.mem_Ioo.mpr ⟨pos, Finset.mem_Iio.mp a⟩)).elim
  · exact (a (Finset.mem_Iio.mpr (Finset.mem_Ioo.mp b).2)).elim
  · rfl
variable {J : Type} {L : J → Type} [∀ j,Group (L j)] [∀ j,TopologicalSpace (L j)] [∀ j,IsTopologicalGroup (L j)]
    (φ : ∀ j,L j →ₜ* G)
theorem liftActualPrefix (f : Z1 G (InternalHom G (BlockSpace D (quotientM n hn)) (ZMod p)))
    (loc : explicitCoeff1 G _ (InternalHom.precomp G (sequenceZM D hn).projDistribMulActionHom)
      continuous_of_discreteTopology (H1pi _ _ f) ∈ shaOne φ _)
    (hasse : ∀ x : shaTwo φ (InternalHom G (ZMod p) (ZMod p)), x.val=0) :
    ∃ F : Z1 G (InternalHom G (BlockSpace D (quotientN n)) (ZMod p)), ∀ g,
      (F.val g).toAddMonoidHom.comp (sequenceWQ D hn).incl=(f.val g).toAddMonoidHom := by
  let S := prefixDual (p:=p) (sequenceWQ D hn)
  let T := prefixDual (p:=p) (sequenceMN D hn)
  obtain ⟨y,hy⟩ := liftFromConnectingSquare S T φ
    (InternalHom.precomp G (sequenceZN D hn).projDistribMulActionHom)
    (InternalHom.precomp G (sequenceZM D hn).projDistribMulActionHom)
    (fun a => by apply InternalHom.ext;apply AddMonoidHom.ext;intro x;rfl)
    (fun a => by apply InternalHom.ext;apply AddMonoidHom.ext;intro x;exact congrArg a.toAddMonoidHom (prefixProjectionSquare D hn x).symm)
    f loc hasse
  exact ⟨y,fun g => congrArg InternalHom.toAddMonoidHom (hy g)⟩
end
end MasseyResearch


#check @TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_naturality
#print axioms TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_naturality
#check @MasseyResearch.deltaLocallyZero
#print axioms MasseyResearch.deltaLocallyZero
#check @MasseyResearch.liftFromConnectingSquare
#print axioms MasseyResearch.liftFromConnectingSquare
#check @MasseyResearch.rowGammaCocycle
#print axioms MasseyResearch.rowGammaCocycle
#check @MasseyResearch.rowConnectingClass
#print axioms MasseyResearch.rowConnectingClass
#check @MasseyResearch.restrictedClassZero
#print axioms MasseyResearch.restrictedClassZero
#check @MasseyResearch.preimageLocallyMultiple
#print axioms MasseyResearch.preimageLocallyMultiple
#check @MasseyResearch.dualShaOntoFromLocalLines
#print axioms MasseyResearch.dualShaOntoFromLocalLines
#check @MasseyResearch.liftActualPrefix
#print axioms MasseyResearch.liftActualPrefix

/- THIRD-PARTY NOTICE • MODIFIED SOURCE
This module includes material adapted for the historical Lean environment.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Licensed under Apache 2.0. See NOTICE, LICENSES/TauCeti-Apache-2.0.txt
and provenance.json for the affected source paths and changes.
-/
