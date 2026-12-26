import Lines21
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
open MasseyResearch PhaseSeventeen NumberField
namespace MasseyProducts
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => Multiplicative (ZMod p)

variable {K : Type} [Field K] [NumberField K]
variable (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
def frobB (B : Finset (Places K)) (v : Places K) : GalS K B :=
  localToGaloisGroupS K B v (τ v) (frob (v.adicCompletion K))
variable {H : Type} [Group H] [Finite H] {B : Finset (Places K)}
variable (S : Set (Places K))
theorem lineTest (D : conditionDOne (p:=p) τ S B ∧ conditionDTwo (p:=p) τ S B)
    (r : GalS K B →* H) (onto : Function.Surjective r) (a b : H →* P)
    (ca : Continuous (a ∘ r)) (cb : Continuous (b ∘ r))
    (sep : ∀ g h, a g=a h → b g=b h → g=h)
    (u : H) (nu : b u≠1) :
    {v : Places K | v∈S ∧ v∉B ∧ r (frobB τ B v)≠1 ∧ r (frobB τ B v)∈Subgroup.zpowers u}.Infinite := by
  let x : globalChars p K B := ⟨fun g => (a (r g)).toAdd, (continuous_of_discreteTopology (f:=Multiplicative.toAdd)).comp ca,
    fun g h => by simp only [map_mul,toAdd_mul]⟩
  let y : globalChars p K B := ⟨fun g => (b (r g)).toAdd, (continuous_of_discreteTopology (f:=Multiplicative.toAdd)).comp cb,
    fun g h => by simp only [map_mul,toAdd_mul]⟩
  let z := (b u).toAdd • x - (a u).toAdd • y
  have val (g) : z.val g=(b u).toAdd * (a (r g)).toAdd - (a u).toAdd * (b (r g)).toAdd := rfl
  obtain ⟨t,ht⟩ := onto u
  have yt : y.val t≠0 := by change (b (r t)).toAdd≠0;rw [ht];exact nu
  have yn : y≠0 := fun h => yt (congrArg (fun w : globalChars p K B => w.val t) h)
  have det : {v : Places K | v∈S ∧ v∉B ∧ z.val (frobB τ B v)=0 ∧ y.val (frobB τ B v)≠0}.Infinite := by
    by_cases hz : z=0
    · apply (D.1 y y yn yn).mono
      rintro v ⟨s,h,_,m⟩
      exact ⟨s,h,by rw [hz];rfl,m⟩
    · apply D.2 z y hz
      intro hy
      obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp hy
      apply yt
      rw [← h]
      change c * z.val t=0
      rw [val,ht];ring
  apply det.mono
  rintro v ⟨s,h,hz,hy⟩
  refine ⟨s,h,fun he => hy (show (b (r _)).toAdd = 0 by rw [he,map_one];rfl),coordinateLine sep u nu _ ?_⟩
  rw [val] at hz
  rw [mul_comm]
  exact sub_eq_zero.mp hz

theorem allLines (D : conditionDOne (p:=p) τ S B ∧ conditionDTwo (p:=p) τ S B)
    [TopologicalSpace H] [DiscreteTopology H]
    (r : GalS K B →ₜ* H) (onto : Function.Surjective r)
    (hr : rankLE p H) (C : Subgroup H) (hc : Nat.card C=p) :
    {v : Places K | v∈S ∧ v∉B ∧ Subgroup.zpowers (r (frobB τ B v))=C}.Infinite := by
  haveI : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (hc.symm ▸ (Fact.out : p.Prime).one_lt)
  obtain ⟨u,hu⟩ := exists_ne (1 : C)
  have un : u.val≠1 := fun h => hu (Subtype.ext h)
  obtain ⟨j,hj⟩ := hr
  let a := (MonoidHom.fst P P).comp j
  let b := (MonoidHom.snd P P).comp j
  have ca : Continuous (a ∘ r) := (continuous_of_discreteTopology (f:=_)).comp r.continuous
  have cb : Continuous (b ∘ r) := (continuous_of_discreteTopology (f:=_)).comp r.continuous
  have sep : ∀ g h, a g=a h → b g=b h → g=h := fun g h s t => hj (Prod.ext s t)
  have hit : {v : Places K | v∈S ∧ v∉B ∧ r (frobB τ B v)≠1 ∧ r (frobB τ B v)∈Subgroup.zpowers u.val}.Infinite := by
    by_cases nb : b u.val=1
    · have na : a u.val≠1 := fun e => un (sep _ _ (e.trans (map_one a).symm) (nb.trans (map_one b).symm))
      exact lineTest τ S D r.toMonoidHom onto b a cb ca (fun g h s t => sep g h t s) _ na
    · exact lineTest τ S D r.toMonoidHom onto a b ca cb sep _ nb
  apply hit.mono
  rintro v ⟨sv,hv,nv,h⟩
  exact ⟨sv,hv,generates ⟨j,hj⟩ C hc ((Subgroup.zpowers_le.mpr u.property) h) nv⟩
end
end MasseyProducts
#check @MasseyProducts.frobB
#print axioms MasseyProducts.frobB
#check @MasseyProducts.lineTest
#print axioms MasseyProducts.lineTest
#check @MasseyProducts.allLines
#print axioms MasseyProducts.allLines
