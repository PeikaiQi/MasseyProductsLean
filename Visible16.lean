import Columns16
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.ContCohomology
open MasseyResearch PhaseThirteen PhaseFourteen NumberField IsDedekindDomain
namespace PhaseSixteen
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 190000
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] (V : Finset (Places K.1))
local notation "OmegaQ" => AlgebraicClosure ℚ
local notation "C" => IsAlgClosure.equiv K.1 (SeparableClosure K.1) OmegaQ
local notation "gc" => autChange (stageIso (↑V : Set (Places K.1)) C)
local notation "F" => galUnramifiedOutside K.1 OmegaQ (↑V)
local notation "A" => zmodRep.{0} F p
theorem finiteAt (cover : primesOverP K.1 p ⊆ V) : Finite (scalarChars p (GalS K.1 (↑V))) := by
  classical
  have card : Nat.card A = p := by
    change Nat.card (ULift.{0} (ZMod p)) = p
    rw [Nat.card_congr (Equiv.ulift : ULift.{0} (ZMod p) ≃ ZMod p),Nat.card_eq_fintype_card,ZMod.card]
  letI : Finite A := Nat.finite_of_card_ne_zero (by rw [card];exact (Fact.out : p.Prime).ne_zero)
  letI : Finite (cohomology A 1) := finite_cohomology_gs K (↑V) A
    (by rw [card]; exact fun v hv => cover ((mem_primesOverP K.1 p v).mpr hv)) 1 (by decide)
  let u := (charComparison A (AddEquiv.ulift : ULift.{0} (ZMod p) ≃+ ZMod p) (fun _ _ => rfl)).choose
  letI : Finite (scalarChars p F) := Finite.of_surjective u u.surjective
  let e : scalarChars p (GalS K.1 (↑V)) ≃ₗ[ZMod p] scalarChars p F := changeChars (p:=p) gc
  exact Finite.of_injective e e.injective
end
end PhaseSixteen

open Matrix TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} [NeZero n] {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ) (hn : 3≤n) (r : L →ₜ* G)
def firstInW {n : ℕ} (hn : 3≤n) : (quotientM n hn).indices :=
  ⟨⟨1,by omega⟩,Finset.mem_Ioo.mpr ⟨by change (0:ℕ)<1;decide,by change 1<n-1;omega⟩⟩
def secondAxis (s : ZMod p) : BlockSpace D (prefixM n hn) :=
  Pi.single (M:=fun _ : (prefixM n hn).indices => ZMod p)
    ⟨⟨1,by omega⟩,Finset.mem_Iio.mpr (by change 1 < n-1; omega)⟩ s
theorem twoCoordinateAction (g : G) (s : ZMod p) :
    g • secondAxis D hn s=secondAxis D hn s+(sequenceZM D hn).incl (χ ⟨0,by omega⟩ g*s) := by
  let k : (prefixM n hn).indices := ⟨⟨1,by omega⟩,Finset.mem_Iio.mpr (by change 1 < n-1; omega)⟩
  funext i
  change (blockMatrix D (prefixM n hn) g).mulVec (Pi.single k s) i=
    Pi.single (M:=fun _ : (prefixM n hn).indices => ZMod p) k s i+Pi.single (M:=fun _ : (prefixM n hn).indices => ZMod p) (zeroInM hn) _ i
  rw [mulVec_single]
  by_cases hi : i=k
  · subst i;have nz : k≠zeroInM hn := fun e => by have := congrArg (fun j : (prefixM n hn).indices => j.val.val) e;change 1=0 at this;omega
    simp [Pi.single_apply,nz,Ne.symm nz,(blockUnitriangular D _ g).2 k]
  · by_cases hz : i=zeroInM hn
    · subst i;simp only [blockMatrix,Matrix.of_apply,if_neg hi,Pi.single_apply,ite_true,hi,Ne.symm hi,ite_false,zero_add]
      exact congrArg (fun x : ZMod p => x*s) (congrFun (D.entry_castSucc_succ ⟨0,by omega⟩) g)
    · have lt : k < i := by
        have h0 : i.val.val≠0 := fun eq => hz (Subtype.ext (Fin.ext eq))
        have h1 : i.val.val≠1 := fun eq => hi (Subtype.ext (Fin.ext eq))
        change (1 : ℕ) < i.val.val;omega
      simp [Pi.single_apply,hi,Ne.symm hi,hz,Ne.symm hz,(blockUnitriangular D _ g).1 lt] <;> exact Or.inl ((blockUnitriangular D (prefixM n hn) g).1 lt)
theorem localFirstCupPrimitive (a : scalarChars p L) :
    placePrimitive r (fun b => (sequenceZM D hn).incl (χ ⟨0,by omega⟩ (r b.1)*a.val b.2)) := by
  refine ⟨fun g => secondAxis D hn (a.val g),continuous_of_discreteTopology.comp a.property.1,fun g h => ?_⟩
  dsimp only
  rw [twoCoordinateAction,a.property.2]
  have add (s t : ZMod p) : secondAxis D hn (s+t)=secondAxis D hn s+secondAxis D hn t := by unfold secondAxis; apply Pi.single_add
  rw [add];abel

theorem scalarPrimitiveIntoPrefix (z : L×L → ZMod p) (a : L → ZMod p) (ca : Continuous a)
    (eq : ∀ g h, a h-a (g*h)+a g=z (g,h)) : placePrimitive r (fun b => (sequenceZM D hn).incl (z b)) := by
  let S := sequenceZM D hn
  exact ⟨S.incl ∘ a,continuous_of_discreteTopology.comp ca,fun g h => by
    change r g • S.incl (a h)-S.incl (a (g*h))+S.incl (a g)=S.incl (z (g,h))
    rw [← S.incl_equivariant,← map_sub,← map_add,← eq];rfl⟩
theorem localCupKillsScalar (z : L×L → ZMod p)
    (cup : ∃ (a : scalarChars p L) (b : L → ZMod p), Continuous b ∧
      ∀ g h, z (g,h)=χ ⟨0,by omega⟩ (r g)*a.val h+(b h-b (g*h)+b g)) :
    placePrimitive r (fun b => (sequenceZM D hn).incl (z b)) := by
  obtain ⟨a,b,cb,eq⟩ := cup
  obtain ⟨u,cu,hu⟩ := localFirstCupPrimitive D hn r a
  obtain ⟨v,cv,hv⟩ := scalarPrimitiveIntoPrefix D hn r (fun x => b x.2-b (x.1*x.2)+b x.1) b cb (fun _ _ => rfl)
  refine ⟨u+v,cu.add cv,fun g h => ?_⟩
  simp only [Pi.add_apply,smul_add,eq]
  rw [map_add]
  have h1 := hu g h;have h2 := hv g h;dsimp only at h1 h2
  rw [← h1,← h2];abel
end
end MasseyResearch


open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] {p : ℕ} [Fact p.Prime]
local instance localAct16 (H : Type) [Group H] : DistribMulAction H (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : H →* AddMonoid.End (ZMod p))
local instance localCont16 (H : Type) [Group H] [TopologicalSpace H] : ContinuousSMul H (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} [NeZero n] (xs : Fin n → scalarChars p G) (D : DefiningSystem G (ZMod p) n (fun i => (xs i).val)) (hn : 3≤n) (r : L →ₜ* G)
def restrictSystem : DefiningSystem L (ZMod p) n (fun i g => (xs i).val (r g)) where
  entry i j := D.entry i j ∘ r
  continuous_entry i j := (D.continuous_entry i j).comp r.continuous
  entry_castSucc_succ i := congrArg (fun q => q ∘ r) (D.entry_castSucc_succ i)
  entry_mul i j lt nc g h := by dsimp only [Function.comp_apply];rw [map_mul,D.entry_mul _ _ lt nc]
  entry_eq_zero i j bad := by rw [D.entry_eq_zero _ _ bad];rfl
def correctionWorks (t : scalarChars p L) := placePrimitive r (fun b =>
  (sequenceZM D hn).incl (D.value (r b.1,r b.2)-t.val b.1*(xs (lastIndex hn)).val (r b.2)))
theorem arbitraryVisibleCorrection (pair : localTateCup L p)
    (nz : pullChar r (xs ⟨0,by omega⟩)≠0) (t : scalarChars p L) : correctionWorks xs D hn r t := by
  let E := farRowTwist (restrictSystem xs D r) hn t.val t.property.1 t.property.2
  let z : Z2 L (ZMod p) := ⟨E.value,E.value_mem_Z2 (fun _ _ => rfl)⟩
  obtain ⟨x,b,cb,eq⟩ := pair _ nz z false
  apply localCupKillsScalar D hn r _ ⟨x,b,cb,?_⟩
  intro g h
  have hz := farRowTwistValue (restrictSystem xs D r) hn t.val t.property.1 t.property.2 g h
  exact hz.symm.trans (eq g h)
theorem prescribedCorrection (pair : localTateCup L p) : ∃ t, correctionWorks xs D hn r t := by
  by_cases f : pullChar r (xs ⟨0,by omega⟩)≠0
  · exact ⟨0,arbitraryVisibleCorrection xs D hn r pair f 0⟩
  by_cases last : pullChar r (xs (lastIndex hn))=0
  · have z (g : L) : (xs (lastIndex hn)).val (r g)=0 := congrArg (fun a : scalarChars p L => a.val g) last
    refine ⟨0,?_⟩
    simpa only [correctionWorks,Submodule.coe_zero,Pi.zero_apply,zero_mul,sub_zero] using lastZeroPrimitive D hn r z
  · let E := restrictSystem xs D r
    let z : Z2 L (ZMod p) := ⟨E.value,E.value_mem_Z2 (fun _ _ => rfl)⟩
    obtain ⟨t,b,cb,eq⟩ := pair _ last z true
    refine ⟨t,scalarPrimitiveIntoPrefix D hn r _ b cb (fun g h => ?_)⟩
    have hv : D.value (r g,r h)=t.val g*(xs (lastIndex hn)).val (r h)+(b h-b (g*h)+b g) := eq g h
    rw [hv];abel
end
end MasseyResearch


#check @PhaseSixteen.finiteAt
#print axioms PhaseSixteen.finiteAt
#check @MasseyResearch.localFirstCupPrimitive
#print axioms MasseyResearch.localFirstCupPrimitive
#check @MasseyResearch.localCupKillsScalar
#print axioms MasseyResearch.localCupKillsScalar
#check @MasseyResearch.restrictSystem
#print axioms MasseyResearch.restrictSystem
#check @MasseyResearch.arbitraryVisibleCorrection
#print axioms MasseyResearch.arbitraryVisibleCorrection
#check @MasseyResearch.prescribedCorrection
#print axioms MasseyResearch.prescribedCorrection
