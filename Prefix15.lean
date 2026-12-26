import Blocks15
import Pull15
set_option linter.all false
set_option quotPrecheck false
noncomputable section
namespace MasseyResearch
noncomputable section
variable {p : ℕ} [Fact p.Prime]
abbrev rationalInvariant := AddCircle (1 : ℚ)
def rationalInvariantMap : ZMod p →+ rationalInvariant :=
  ZMod.lift p ⟨AddMonoidHom.mk' (fun j : ℤ => (↑((j:ℚ)/p) : rationalInvariant)) (by simp [add_div]),
    by simp [div_self (NeZero.ne _)]⟩
theorem rationalInvariantNat (n : ℕ) : rationalInvariantMap (n : ZMod p)=(↑((n:ℚ)/p) : rationalInvariant) := by
  have cast (i : ℤ) : rationalInvariantMap (i : ZMod p)=(↑((i:ℚ)/p) : rationalInvariant) := by simp [rationalInvariantMap]
  simpa using cast n
theorem rationalInvariantInjective : Function.Injective (rationalInvariantMap (p:=p)) := by
  intro a b eq
  let u : rationalInvariant := ↑((1:ℚ)/p)
  have val (z : ZMod p) : rationalInvariantMap z=z.val • u := by
    rw [← ZMod.natCast_zmod_val z] at ⊢
    rw [rationalInvariantNat,ZMod.natCast_zmod_val]
    simpa only [mul_one] using (AddCircle.natCast_div_mul_eq_nsmul (p:=(1:ℚ)) (q:=(p:ℚ)) 1 z.val)
  rw [val,val] at eq
  apply ZMod.val_injective
  apply nsmul_injOn_Iio_addOrderOf _ _ eq <;> rw [show addOrderOf u=p from AddCircle.addOrderOf_period_div (p:=(1:ℚ)) (Fact.out : Nat.Prime p).pos] <;> exact ZMod.val_lt _
theorem rationalInvariantImage (y : rationalInvariant) : y∈(rationalInvariantMap (p:=p)).range ↔ p • y=0 := by
  constructor
  · rintro ⟨z,rfl⟩;rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul,map_zero]
  · intro zero;obtain ⟨m,_,eq⟩ := (AddCircle.nsmul_eq_zero_iff (Fact.out : Nat.Prime p).pos).mp zero
    exact ⟨m,by simpa only [rationalInvariantNat,mul_one] using eq⟩
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable {J : Type} {L : J → Type} [∀ j,Group (L j)] [∀ j,TopologicalSpace (L j)] [∀ j,IsTopologicalGroup (L j)] (maps : ∀ j,L j →ₜ* G)
variable {n : ℕ} (hn : 3≤n) {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ)
abbrev prefixDualSha := shaOne maps (InternalHom G (BlockSpace D (prefixM n hn)) (ZMod p))
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 1200000
variable {p n : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {χ : Fin n → G → ZMod p} {J : Type} {L : J → Type} [∀ j,Group (L j)] [∀ j,TopologicalSpace (L j)] [∀ j,IsTopologicalGroup (L j)]
    (r : ∀ j,L j →ₜ* G)
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
def relativePrefixPairing (hn : 3≤n) (D : DefiningSystem G (ZMod p) n χ) := ∃
  (PM : shaTwo r (BlockSpace D (prefixM n hn)) ≃+ (prefixDualSha r hn D →+ ZMod p))
  (PW : shaTwo r (smallRow D hn) ≃+ (shaOne r (InternalHom G (smallRow D hn) (ZMod p)) →+ ZMod p)),
  ∀ x y,PW (pushShaTwo r (sequenceZM D hn).projDistribMulActionHom x) y=PM x (pushShaOne r (projectedDual (ZMod p) (sequenceZM D hn)) y)
theorem homPrime {A : Type} [AddCommGroup A] [DistribMulAction G A] (m : InternalHom G A (ZMod p)) : p • m=0 := by
  apply InternalHom.ext;apply AddMonoidHom.ext;intro w;change p • m.toAddMonoidHom w=0;rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
end
end MasseyResearch
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
open scoped NumberField
namespace MasseyResearch
noncomputable section
variable (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
noncomputable def primesOverP : Finset (Places K) :=
  (Ideal.finite_factors (I:=Ideal.span {(p : 𝓞 K)}) (by
    rw [ne_eq,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot];exact_mod_cast (Fact.out : p.Prime).ne_zero)).toFinset

theorem mem_primesOverP (v : Places K) : v ∈ primesOverP K p ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  simp only [primesOverP,Set.Finite.mem_toFinset,Set.mem_setOf_eq,Ideal.dvd_span_singleton]
end
end MasseyResearch
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 750000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable (e : placeEmbeddings K)
variable (U : Set (Places K))
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (D : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
def prefixGlobalPairing := ∃
  (PM : shaTwo (selectedLoc e U) (BlockSpace D (prefixM n hn)) ≃+
    (arithmeticShaOne (A:=InternalHom (GalS K U) (BlockSpace D (prefixM n hn)) (ZMod p)) U e →+ ZMod p))
  (PW : shaTwo (selectedLoc e U) (smallRow D hn) ≃+
    (arithmeticShaOne (A:=InternalHom (GalS K U) (smallRow D hn) (ZMod p)) U e →+ ZMod p)),
  ∀ x y, PW (pushShaTwo (selectedLoc e U) (sequenceZM D hn).projDistribMulActionHom x) y =
    PM x (pushShaOne (selectedLoc e U) (projectedDual (ZMod p) (sequenceZM D hn)) y)
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)] (e : placeEmbeddings K)
def reducedStages := (∀ B A : Finset (Places K),primesOverP K p⊆B → Disjoint B A → finiteOrthogonality (p:=p) e B A) ∧
  ∀ V : Finset (Places K),primesOverP K p⊆V →
    ∀ n (hn : 3≤n) (χ : Fin n → GalS K V → ZMod p) (D : DefiningSystem (GalS K V) (ZMod p) n χ),prefixGlobalPairing e (↑V) D hn
end
end MasseyResearch
open MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 1300000
variable {p : ℕ} [Fact p.Prime]
  {X Y A B : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A] [AddCommGroup B]

def torsionCoordinates :
    ZMod p ≃+ (AddMonoidHom.ker (nsmulAddMonoidHom (α:=rationalInvariant) p)) := by
  let f := (rationalInvariantMap (p:=p)).codRestrict
    (AddMonoidHom.ker (nsmulAddMonoidHom (α:=rationalInvariant) p))
    (fun a => (rationalInvariantImage _).mp ⟨a,rfl⟩)
  exact AddEquiv.ofBijective f ⟨fun _ _ h => rationalInvariantInjective (congrArg Subtype.val h),
    fun x => by
      obtain ⟨a,ha⟩ := (rationalInvariantImage (p:=p) x.val).mpr x.property
      exact ⟨a,Subtype.ext ha⟩⟩

def dualCoordinates (k : ∀ y : Y, p • y = 0) :
    (Y →+ rationalInvariant) ≃+ (Y →+ ZMod p) := by
  let i := AddMonoidHom.compHom (rationalInvariantMap (p:=p)) (M:=Y)
  refine (AddEquiv.ofBijective i ⟨?_,?_⟩).symm
  · intro f g h
    exact AddMonoidHom.ext fun y => rationalInvariantInjective (DFunLike.congr_fun h y)
  · intro f
    have h (y : Y) : f y ∈ (rationalInvariantMap (p:=p)).range :=
      (rationalInvariantImage _).mpr (by rw [← map_nsmul,k,map_zero])
    choose a ha using h
    refine ⟨AddMonoidHom.mk' a ?_, AddMonoidHom.ext ha⟩
    intro x y
    apply rationalInvariantInjective
    rw [map_add,ha,ha,ha,map_add]

theorem coordinatesApply (k : ∀ y : Y, p • y = 0)
    (f : Y →+ rationalInvariant) (y : Y) :
    rationalInvariantMap (dualCoordinates k f y) = f y :=
  DFunLike.congr_fun ((dualCoordinates k).symm_apply_apply f) y

def transportPerfect (a : X ≃+ A) (b : Y ≃+ B)
    (P : A →+ B →+ rationalInvariant) (perfect : Function.Bijective P)
    (k : ∀ y : Y, p • y = 0) : X ≃+ (Y →+ ZMod p) :=
  (a.trans (AddEquiv.ofBijective P perfect)).trans
    ((dualCoordinates (p:=p) (fun t => b.symm.injective (by rw [map_nsmul,k,map_zero]))).trans
      (changeFunctional b.symm p))

theorem transportedValue (a : X ≃+ A) (b : Y ≃+ B)
    (P : A →+ B →+ rationalInvariant) (perfect : Function.Bijective P)
    (k : ∀ y : Y, p • y = 0) (x : X) (y : Y) :
    rationalInvariantMap (transportPerfect a b P perfect k x y) = P (a x) (b y) := by
  let k' : ∀ t : B, p • t = 0 := fun t => b.symm.injective (by rw [map_nsmul,k,map_zero])
  exact coordinatesApply k' (P (a x)) (b y)

end
end PhaseThirteen
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 250000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable (e : placeEmbeddings K)

theorem killedDualSha {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {J : Type} {L : J → Type} [∀ j,Group (L j)] [∀ j,TopologicalSpace (L j)] [∀ j,IsTopologicalGroup (L j)]
    (r : ∀ j,L j →ₜ* G)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    [ContinuousSMul G (InternalHom G M (ZMod p))]
    (x : shaOne r (InternalHom G M (ZMod p))) : p • x = 0 := by
  apply Subtype.ext
  change p • x.val = 0
  obtain ⟨z,h⟩ := QuotientAddGroup.mk_surjective x.val
  have hz : p • z = 0 := Subtype.ext (funext fun g => homPrime (z.val g))
  rw [← h]
  change p • H1pi G (InternalHom G M (ZMod p)) z = 0
  rw [← map_nsmul,hz,map_zero]

theorem flipTransport
    {A B C E X Y Z T : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup E]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup T]
    (a : X ≃+ A) (b : Y ≃+ B) (c : Z ≃+ C) (d : T ≃+ E)
    (P : B →+ A →+ rationalInvariant) (Q : E →+ C →+ rationalInvariant)
    (hp : Function.Bijective P.flip) (hq : Function.Bijective Q.flip)
    (f : E →+ B) (g : A →+ C) (i : T →+ Y) (j : X →+ Z)
    (sf : ∀ y, b (i y) = f (d y)) (sg : ∀ x, c (j x) = g (a x))
    (adj : ∀ y x, P (f y) x = Q y (g x))
    (ky : ∀ y : Y,p • y=0) (kt : ∀ t : T,p • t=0) :
    ∃ (R : X ≃+ (Y →+ ZMod p)) (S : Z ≃+ (T →+ ZMod p)), ∀ x y, S (j x) y = R x (i y) := by
  refine ⟨transportPerfect a b P.flip hp ky, transportPerfect c d Q.flip hq kt, ?_⟩
  intro x y
  apply rationalInvariantInjective
  rw [transportedValue,transportedValue,sf,sg]
  exact (adj (d y) (a x)).symm

variable (U : Set (Places K)) {n : ℕ} {χ : Fin n → GalS K U → ZMod p}
  (D : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)

theorem relativeIsStage :
    relativePrefixPairing (selectedLoc e U) hn D ↔ prefixGlobalPairing e U D hn := Iff.rfl

theorem transportPrefix
    {A B C E : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup E]
    (a : shaTwo (selectedLoc e U) (BlockSpace D (prefixM n hn)) ≃+ A)
    (b : prefixDualSha (selectedLoc e U) hn D ≃+ B)
    (c : shaTwo (selectedLoc e U) (smallRow D hn) ≃+ C)
    (d : shaOne (selectedLoc e U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)) ≃+ E)
    (P : B →+ A →+ rationalInvariant) (Q : E →+ C →+ rationalInvariant)
    (hp : Function.Bijective P.flip) (hq : Function.Bijective Q.flip)
    (f : E →+ B) (g : A →+ C)
    (sf : ∀ y, b (pushShaOne (selectedLoc e U) (projectedDual (ZMod p) (sequenceZM D hn)) y) = f (d y))
    (sg : ∀ x, c (pushShaTwo (selectedLoc e U) (sequenceZM D hn).projDistribMulActionHom x) = g (a x))
    (adj : ∀ y x, P (f y) x = Q y (g x)) :
    prefixGlobalPairing e U D hn := by
  have both := flipTransport (p:=p)
    (X:=↥(shaTwo (selectedLoc e U) (BlockSpace D (prefixM n hn))))
    (Y:=↥(prefixDualSha (selectedLoc e U) hn D))
    (Z:=↥(shaTwo (selectedLoc e U) (smallRow D hn)))
    (T:=↥(shaOne (selectedLoc e U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p))))
    (A:=A) (B:=B) (C:=C) (E:=E) a b c d P Q hp hq f g
    (pushShaOne (selectedLoc e U) (projectedDual (ZMod p) (sequenceZM D hn)))
    (pushShaTwo (selectedLoc e U) (sequenceZM D hn).projDistribMulActionHom)
    sf sg adj (killedDualSha (p:=p) (M:=BlockSpace D (prefixM n hn)) (selectedLoc e U))
    (killedDualSha (p:=p) (M:=smallRow D hn) (selectedLoc e U))
  exact (relativeIsStage e U D hn).mp both
end
end PhaseThirteen
open GroundTheory.ProfCoh CategoryTheory TauCeti TauCeti.ContCohomology MasseyResearch
namespace PhaseThirteen
noncomputable section
set_option maxHeartbeats 660000
set_option synthInstance.maxHeartbeats 60000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  (e : placeEmbeddings K) (V : Finset (Places K))
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
theorem killPrime {A : Type} [AddCommGroup A] [Module (ZMod p) A] (x : A) : p • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

end
end PhaseThirteen
#check @PhaseThirteen.transportPrefix
#print axioms PhaseThirteen.transportPrefix
#check @PhaseThirteen.flipTransport
#print axioms PhaseThirteen.flipTransport
#check @MasseyResearch.prefixGlobalPairing
#print axioms MasseyResearch.prefixGlobalPairing
#check @MasseyResearch.reducedStages
#print axioms MasseyResearch.reducedStages
#check @MasseyResearch.mem_primesOverP
#print axioms MasseyResearch.mem_primesOverP
