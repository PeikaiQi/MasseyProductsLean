import Detect20
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
open NumberField GroundTheory.Global GroundTheory.LocalField IsDedekindDomain
namespace PhaseTwenty
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable (e : placeEmbeddings K) (B : Finset (Places K))
variable (F : Type) [Field F] {ζ : F} (prim : IsPrimitiveRoot ζ p)
local instance : TopologicalSpace (rootModule p F) := ⊥
local instance : DiscreteTopology (rootModule p F) := ⟨rfl⟩
local instance : Module (ZMod p) (rootModule p F) := AddCommGroup.zmodModule (rootKilled p F)
variable [DistribMulAction (GalS K B) (rootModule p F)] [ContinuousSMul (GalS K B) (rootModule p F)]
include prim in
theorem rootPrimeDetection (a : globalChars p K B) (ha : a≠0)
    (b : H1 (GalS K B) (rootModule p F)) (hb : b≠0) :
    {v : Places K | v∉B ∧ charLoc (fun v => e (.inl v)) B v a≠0 ∧ localRestrictionOne (restrictedLoc K e B (.inl v)) b≠0}.Infinite := by
  classical
  let M := rootModule p F
  letI : Fintype M := Fintype.ofFinite M
  have card : Nat.card M=p := prim.card_rootsOfUnity
  let ι : ZMod p ≃+ M := (zmodAddEquivOfGenerator (IsAddCyclic.exists_generator (α:=M)).choose_spec card)
  let α := MulAction.toPermHom (GalS K B) M
  let Q := α.range
  letI : Fintype Q := Fintype.ofFinite Q
  have nz : ι 1≠0 := fun h => one_ne_zero (ι.injective (h.trans ι.map_zero.symm))
  let ev (x : Q) : {z : M // z≠0} := ⟨x.val (ι 1),by
    obtain ⟨_,g,rfl⟩ := x
    exact fun hz => nz ((MulAction.injective g) (hz.trans (smul_zero g).symm))⟩
  have inj : Function.Injective ev := by
    rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ eq
    have atOne : g • ι 1=h • ι 1 := congrArg Subtype.val eq
    apply Subtype.ext;apply Equiv.ext;intro x
    obtain ⟨c,rfl⟩ := ι.surjective x
    have form : ι c=c.val • ι 1 := by rw [← map_nsmul ι,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one]
    change g • ι c=h • ι c
    rw [form,smul_comm g,smul_comm h,atOne]
  have bound : Fintype.card Q<p := by
    rw [← Nat.card_eq_fintype_card,← card]
    exact (Nat.card_le_card_of_injective ev inj).trans_lt (by classical simpa only [Nat.card_eq_fintype_card] using (Fintype.card_subtype_lt (p:=fun z : M => z≠0) (x:=0) (by simp)))
  letI : TopologicalSpace Q := ⊥
  haveI : DiscreteTopology Q := ⟨rfl⟩
  let i (u : Q) (x : M) := u.val x
  have inj' : Function.Injective i := fun _ _ h => Subtype.ext (Equiv.ext (congrFun h))
  have c' : Continuous (i ∘ α.rangeRestrict) := continuous_pi fun x =>
      (continuous_id (X:=GalS K B)).smul (continuous_const (y:=x))
  have c := (continuous_of_discreteTopology (f:=Function.invFun i)).comp c'
  rw [← Function.comp_assoc, (Function.leftInverse_invFun inj').comp_eq_id,Function.id_comp] at c
  apply detectPair e B ι ⟨α.rangeRestrict,c⟩ α.rangeRestrict_surjective _ _ a ha b hb
  · exact (CharP.cast_eq_zero_iff (ZMod p) p _).not.mpr (Nat.not_dvd_of_pos_of_lt Fintype.card_pos bound)
  · intro g hg x;exact Equiv.congr_fun (congrArg Subtype.val (show α.rangeRestrict g=1 from hg)) x
end
end PhaseTwenty

#check @PhaseTwenty.rootPrimeDetection
#print axioms PhaseTwenty.rootPrimeDetection
