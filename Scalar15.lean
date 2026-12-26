import End15
set_option linter.all false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
open Matrix TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {J : Type} {L : J → Type} [∀ j, Group (L j)] [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
    (r : ∀ j,L j →ₜ* G) {p : ℕ} [Fact p.Prime]
    {A B : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B]
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩

theorem shaCancelOne (f : A →+[G] B) (g : B →+[G] A) (h : ∀ a,g (f a)=a)
    (x : shaOne r A) : pushShaOne r g (pushShaOne r f x)=x := by
  apply Subtype.ext
  change explicitCoeff1 G B g continuous_of_discreteTopology (explicitCoeff1 G A f continuous_of_discreteTopology x.val)=x.val
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective x.val
  rw [← hz]
  apply congrArg (H1pi G A)
  apply Subtype.ext
  funext t
  exact h (z.val t)
def shaChangeOne (e : A ≃+ B) (h : ∀ (g : G) (x : A),e (g • x)=g • e x) :
    shaOne r A ≃+ shaOne r B := by
  let f : A →+[G] B := {e.toAddMonoidHom with map_smul' := h}
  have he (g : G) (x : B) : e.symm (g • x)=g • e.symm x := by
    apply e.injective
    rw [h,e.apply_symm_apply,e.apply_symm_apply]
  let g : B →+[G] A := {e.symm.toAddMonoidHom with map_smul' := he}
  exact { pushShaOne r f with
          invFun := pushShaOne r g
          left_inv := shaCancelOne r f g e.symm_apply_apply
          right_inv := shaCancelOne r g f e.apply_symm_apply }

theorem shaCancelTwo (f : A →+[G] B) (g : B →+[G] A) (h : ∀ a,g (f a)=a)
    (x : shaTwo r A) : pushShaTwo r g (pushShaTwo r f x)=x := by
  apply Subtype.ext
  change explicitCoeff2 G B g continuous_of_discreteTopology (explicitCoeff2 G A f continuous_of_discreteTopology x.val)=x.val
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective x.val
  rw [← hz]
  apply congrArg (H2pi G A)
  apply Subtype.ext
  funext t
  exact h (z.val t)
def shaChangeTwo (e : A ≃+ B) (h : ∀ (g : G) (x : A),e (g • x)=g • e x) :
    shaTwo r A ≃+ shaTwo r B := by
  let f : A →+[G] B := {e.toAddMonoidHom with map_smul' := h}
  have he (g : G) (x : B) : e.symm (g • x)=g • e.symm x := by
    apply e.injective
    rw [h,e.apply_symm_apply,e.apply_symm_apply]
  let g : B →+[G] A := {e.symm.toAddMonoidHom with map_smul' := he}
  exact { pushShaTwo r f with
          invFun := pushShaTwo r g
          left_inv := shaCancelTwo r f g e.symm_apply_apply
          right_inv := shaCancelTwo r g f e.apply_symm_apply }

def emptyThree (G : Type) [Group G] [TopologicalSpace G] (p : ℕ) [Fact p.Prime] :
    DefiningSystem G (ZMod p) 3 (fun _ _ => 0) where
  entry := fun _ _ _ => 0
  continuous_entry _ _ := continuous_const
  entry_castSucc_succ _ := rfl
  entry_mul := by intros; simp
  entry_eq_zero := by intros; rfl

abbrev thirdRow (G : Type) [Group G] [TopologicalSpace G] (p : ℕ) [Fact p.Prime] :=
  smallRow (emptyThree G p) (by decide)

abbrev columnOne : (quotientM 3 (by decide)).indices := ⟨1,by decide⟩
theorem columnUnique (j : (quotientM 3 (by decide)).indices) : j=columnOne := by
  apply Subtype.ext;apply Fin.ext
  obtain ⟨a,b⟩ := Finset.mem_Ioo.mp j.property
  change 0<j.val.val at a
  change j.val.val<2 at b
  change j.val.val=1;omega

theorem thirdFixed (g : G) (x : thirdRow G p) : g • x=x := by
  funext i
  change (∑ j,blockMatrix (emptyThree G p) (quotientM 3 (by decide)) g i j*x j)=x i
  rw [Finset.sum_eq_single i]
  · rw [(blockUnitriangular _ _ g).2,one_mul]
  · intro j _ h;exact (h ((columnUnique j).trans (columnUnique i).symm)).elim
  · simp

def thirdEval : thirdRow G p ≃+ ZMod p where
  toFun x := x columnOne
  invFun z := fun _ => z
  left_inv x := funext fun j => congrArg x (columnUnique j).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

def cyclicFunctional (e : A ≃+ ZMod p) : InternalHom G A (ZMod p) ≃+ ZMod p where
  toFun f := f.toAddMonoidHom (e.symm 1)
  invFun s := InternalHom.of G ⟨⟨fun x => e x*s,by simp⟩,fun x y => by simp [add_mul]⟩
  left_inv f := by
    apply InternalHom.ext;apply AddMonoidHom.ext;intro a
    change e a*f.toAddMonoidHom (e.symm 1)=f.toAddMonoidHom a
    have eq : (e a).val • e.symm 1=a := by
      apply e.injective
      rw [map_nsmul,e.apply_symm_apply,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one]
    exact (by rw [← ZMod.natCast_zmod_val (e a),← nsmul_eq_mul,← map_nsmul,eq])
  right_inv s := by change e (e.symm 1)*s=s;rw [e.apply_symm_apply,one_mul]
  map_add' _ _ := rfl


theorem scalarFromThird
    (pair : Nonempty (shaTwo r (thirdRow G p) ≃+
      (shaOne r (InternalHom G (thirdRow G p) (ZMod p)) →+ ZMod p))) :
    Nonempty (shaTwo r (InternalHom G (ZMod p) (ZMod p)) ≃+
      (shaOne r (ZMod p) →+ ZMod p)) := by
  let u := (cyclicFunctional (G:=G) (AddEquiv.refl (ZMod p))).trans
    (thirdEval (G:=G) (p:=p)).symm
  have hu (g : G) x : u (g • x) = g • u x := by rw [thirdFixed];rfl
  let v := cyclicFunctional (G:=G) (thirdEval (G:=G) (p:=p))
  have hv (g : G) x : v (g • x) = g • v x := by
    change x.toAddMonoidHom (g⁻¹ • (thirdEval (G:=G) (p:=p)).symm 1)=_
    rw [thirdFixed];rfl
  obtain ⟨P⟩ := pair
  let W := shaChangeOne r v hv
  let D := changeFunctional (X:=↥(shaOne r (InternalHom G (thirdRow G p) (ZMod p)))) (Y:=↥(shaOne r (ZMod p))) W p
  exact ⟨(shaChangeTwo r u hu).trans (P.trans D)⟩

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
def scalarGlobalPairing := Nonempty (shaTwo (selectedLoc e U) (InternalHom (GalS K U) (ZMod p) (ZMod p)) ≃+
  (arithmeticShaOne (A:=ZMod p) U e →+ ZMod p))
theorem scalarDualHasse (pair : scalarGlobalPairing (p:=p) e U) (zero : ∀ x : arithmeticShaOne (A:=ZMod p) U e,x.val=0)
    (x : shaTwo (selectedLoc e U) (InternalHom (GalS K U) (ZMod p) (ZMod p))) : x.val=0 := by
  obtain ⟨P⟩ := pair
  suffices x=0 by rw [this];rfl
  apply P.injective;rw [P.map_zero];apply AddMonoidHom.ext;intro y
  have hy : y=0 := Subtype.ext (zero y)
  exact (congrArg (P x) hy).trans (P x).map_zero
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)] (e : placeEmbeddings K)
def stageGlobalInputs := (∀ B A : Finset (Places K),primesOverP K p⊆B → Disjoint B A → finiteOrthogonality (p:=p) e B A) ∧
  ∀ V : Finset (Places K),primesOverP K p⊆V → scalarGlobalPairing (p:=p) e (↑V) ∧
    ∀ n (hn : 3≤n) (χ : Fin n → GalS K V → ZMod p) (D : DefiningSystem (GalS K V) (ZMod p) n χ),prefixGlobalPairing e (↑V) D hn
theorem recoverScalarStages (pt : reducedStages (p:=p) e) : stageGlobalInputs (p:=p) e := by
  refine ⟨pt.1,fun V hv => ⟨?_,pt.2 V hv⟩⟩
  obtain ⟨_,q,_⟩ := pt.2 V hv 3 (by decide) _ (emptyThree (GalS K V) p)
  exact scalarFromThird (p:=p) (selectedLoc e V) ⟨q⟩

end
end MasseyResearch

open GroundTheory.Global MasseyResearch NumberField
namespace PhaseFifteen
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)]
  (e : placeEmbeddings K.1) (parity : Odd p ∨ IsTotallyComplex K.1)
include parity in
theorem ordinaryInputs (h : hasRoots K.1 p) : stageGlobalInputs (p:=p) e :=
  recoverScalarStages e (ordinaryStages e parity h)
end PhaseFifteen
#check @MasseyResearch.shaChangeOne
#print axioms MasseyResearch.shaChangeOne
#check @MasseyResearch.shaChangeTwo
#print axioms MasseyResearch.shaChangeTwo
#check @MasseyResearch.scalarFromThird
#print axioms MasseyResearch.scalarFromThird
#check @MasseyResearch.scalarGlobalPairing
#print axioms MasseyResearch.scalarGlobalPairing
#check @MasseyResearch.scalarDualHasse
#print axioms MasseyResearch.scalarDualHasse
#check @MasseyResearch.stageGlobalInputs
#print axioms MasseyResearch.stageGlobalInputs
#check @MasseyResearch.recoverScalarStages
#print axioms MasseyResearch.recoverScalarStages
#check @PhaseFifteen.ordinaryInputs
#print axioms PhaseFifteen.ordinaryInputs
