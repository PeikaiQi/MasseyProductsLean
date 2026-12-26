import Cycle20
open PhaseSeventeen
set_option linter.all false
set_option maxHeartbeats 1600000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B ⊆ U)
variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
variable [DistribMulAction (GalS K B) A] [DistribMulAction (GalS K U) A]
variable (act : ∀ (g : GalS K U) (a : A), (transition K h g) • a = g • a)

theorem oneCycle20 {G : Type} [Group G] [TopologicalSpace G] [DistribMulAction G A] (z : Z1 G A) : z.val 1=0 := by
  have he := (mem_Z1_iff.mp z.property).2 1 1
  simpa using he.symm
include act

theorem descendRamificationCocycle (c : Z1 (GalS K U) A)
    (unram : ∀ v ∈ U, v ∉ B → ∀ τ (g : AbsoluteGaloisGroup (v.adicCompletion K)),
      g ∈ PhaseSeventeen.inertia (v.adicCompletion K) → c.val (localToGaloisGroupS K U v τ g)=0) :
    ∃ b : Z1 (GalS K B) A, ∀ g, b.val (transition K h g)=c.val g := by
  classical
  let q := transition K h
  obtain ⟨cont,law⟩ := (mem_Z1_iff).mp c.property
  have one := oneCycle20 c
  let H : Subgroup (GalS K U) := {
    carrier := {g | c.val g=0}
    one_mem' := one
    mul_mem' := fun {a b} ha hb => by change c.val (a*b)=0;rw [law,show c.val a=0 from ha,show c.val b=0 from hb,smul_zero,zero_add]
    inv_mem' := fun {a} ha => by
      have e := law a⁻¹ a
      rw [inv_mul_cancel,one,show c.val a=0 from ha,smul_zero,zero_add] at e
      exact e.symm }
  have hk : q.ker ≤ H := (relativeInertiaKernel K h H (isClosed_singleton.preimage cont)).mpr unram
  have fibers {g k : GalS K U} (eq : q g=q k) : c.val g=c.val k := by
    have hz : c.val (g⁻¹*k)=0 := hk (by change q (g⁻¹*k)=1;rw [map_mul,map_inv,eq,inv_mul_cancel])
    have e := law g (g⁻¹*k)
    rw [mul_inv_cancel_left,hz,smul_zero,zero_add] at e;exact e.symm
  have sur := transitionOnto K h
  let s (x : GalS K B) := (sur x).choose
  let b (x : GalS K B) := c.val (s x)
  have qs (x) : q (s x)=x := (sur x).choose_spec
  have back (g) : b (q g)=c.val g := fibers (qs _)
  have qb : Topology.IsQuotientMap q := transitionQuotient h
  refine ⟨⟨b,mem_Z1_iff.mpr ⟨qb.continuous_iff.mpr (by rw [show b ∘ q = c.val from funext back];exact cont),?_⟩⟩,back⟩
  intro g k
  rw [← qs g,← qs k,← map_mul,back,back,back,law,act]

theorem principalInertiaZero (c : GalS K U → A) (v : Places K) (hn : v ∉ B)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (principal : ∃ a : A, ∀ g, c (localToGaloisGroupS K U v τ g) = (localToGaloisGroupS K U v τ g) • a-a)
    (g : AbsoluteGaloisGroup (v.adicCompletion K)) (hg : g ∈ PhaseSeventeen.inertia (v.adicCompletion K)) :
    c (localToGaloisGroupS K U v τ g)=0 := by
  obtain ⟨a,ha⟩ := principal
  rw [ha,← act,transitionLocal,localToGaloisGroupS_eq_one_of_mem_inertia K hn τ hg,one_smul,sub_self]
end MasseyResearch


open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B ⊆ U)
variable (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
variable [DistribMulAction (GalS K B) A] [DistribMulAction (GalS K U) A]
  [ContinuousSMul (GalS K B) A] [ContinuousSMul (GalS K U) A]
variable (act : ∀ (g : GalS K U) (a : A), (transition K h g) • a = g • a)

noncomputable abbrev ramInflation := explicitMap1 (GalS K B) A (GalS K U) A (transition K h)
  (AddMonoidHom.id A) continuous_id act

theorem ramInflation_injective : Function.Injective (ramInflation h A act) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective x
  change ramInflation h A act (c : H1 (GalS K B) A) = 0 at hx
  rw [ramInflation,explicitMap1_mk,H1pi_eq_zero_iff,mem_B1_iff] at hx
  obtain ⟨a,ha⟩ := hx
  change (c : H1 (GalS K B) A)=0
  apply H1pi_eq_zero_iff.mpr
  apply mem_B1_iff.mpr
  refine ⟨a,?_⟩;intro g
  obtain ⟨u,rfl⟩ := transitionOnto K h g
  exact (congrArg (fun t => t-a) (act u a)).trans (ha u)

end MasseyResearch
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B ⊆ U)
  {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction (GalS K B) A] [DistribMulAction (GalS K U) A]
  [ContinuousSMul (GalS K B) A] [ContinuousSMul (GalS K U) A]
  (act : ∀ (g : GalS K U) (a : A), transition K h g • a=g • a)
theorem conjugateZero20 {G : Type} [Group G] [TopologicalSpace G] [DistribMulAction G A]
    [ContinuousSMul G A] (c : Z1 G A) (r u : G) (hz : c.val u=0)
    (triv : ∀ a : A, u • a=a) : c.val (r⁻¹*u*r)=0 := by
  have law := (mem_Z1_iff.mp c.property).2
  rw [mul_assoc,law,law,triv,hz,add_zero]
  have e := law r⁻¹ r
  rw [inv_mul_cancel,oneCycle20 c] at e
  exact e.symm

include act in
theorem chosenInertiaDescent
    (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (f : Z1 (GalS K U) A)
    (kill : ∀ v∈U, v∉B → ∀ g∈PhaseSeventeen.inertia (v.adicCompletion K),
      f.val (localToGaloisGroupS K U v (τ v) g)=0) :
    ∃ b : Z1 (GalS K B) A, ∀ g, b.val (transition K h g)=f.val g := by
  apply descendRamificationCocycle h act f
  intro v hv hn σ g hg
  obtain ⟨r,hr⟩ := embeddingsDiffer (τ v) σ
  rw [← hr, localToGaloisGroupS_comp]
  apply conjugateZero20 f _ _ (kill v hv hn g hg)
  intro a
  rw [← act,transitionLocal,localToGaloisGroupS_eq_one_of_mem_inertia K hn _ hg,one_smul]

theorem descendArithmeticSha (e : placeEmbeddings K) (x : arithmeticShaOne (A:=A) U e) :
    ∃! y : arithmeticShaOne (A:=A) B e, ramInflation h A act y.val=x.val := by
  obtain ⟨f,hf⟩ := QuotientAddGroup.mk_surjective x.val
  have principal (j : ramifiedAndInfinite U) : locallyPrincipal f.val (restrictedLoc K e U j.val) := by
    apply (restrictedClassZero _ _).mp
    rw [show H1pi _ A f=x.val from hf]
    exact AddSubgroup.mem_iInf.mp x.property j
  obtain ⟨b,hb⟩ := chosenInertiaDescent h act (fun v => e (.inl v)) f (fun v hv hn =>
    principalInertiaZero h act f.val v hn (e (.inl v)) (principal ⟨.inl v,hv⟩))
  have back : ramInflation h A act (H1pi _ A b)=x.val := by
    change ramInflation h A act (b : H1 (GalS K B) A)=x.val
    rw [ramInflation,explicitMap1_mk,← hf]
    exact congrArg (H1pi _ A) (Subtype.ext (funext hb))
  have mem : H1pi _ A b ∈ arithmeticShaOne B e := by
    apply AddSubgroup.mem_iInf.mpr;intro j
    apply (restrictedClassZero _ _).mpr
    have hj : j.val ∈ ramifiedAndInfinite U := by
      obtain ⟨j,hj⟩ := j; cases j with
      | inl v => exact h hj
      | inr w => trivial
    obtain ⟨a,ha⟩ := principal ⟨j.val,hj⟩
    refine ⟨a,fun g => ?_⟩
    have eq : transition K h (restrictedLoc K e U j.val g)=restrictedLoc K e B j.val g :=
      transitionSpec K h (absoluteLoc K e j.val g)
    rw [← eq,hb,act,ha]
  exact ⟨⟨_,mem⟩,back,fun _ eq => Subtype.ext (ramInflation_injective h A act (eq.trans back.symm))⟩

end MasseyResearch

#check @MasseyResearch.oneCycle20
#print axioms MasseyResearch.oneCycle20
#check @MasseyResearch.descendRamificationCocycle
#print axioms MasseyResearch.descendRamificationCocycle
#check @MasseyResearch.principalInertiaZero
#print axioms MasseyResearch.principalInertiaZero
#check @MasseyResearch.ramInflation_injective
#print axioms MasseyResearch.ramInflation_injective
#check @MasseyResearch.chosenInertiaDescent
#print axioms MasseyResearch.chosenInertiaDescent
#check @MasseyResearch.restrictedClassZero
#print axioms MasseyResearch.restrictedClassZero
#check @MasseyResearch.descendArithmeticSha
#print axioms MasseyResearch.descendArithmeticSha
