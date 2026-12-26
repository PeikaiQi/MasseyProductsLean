import Cycles16
open GroundTheory.ProfCoh CategoryTheory PhaseThirteen PhaseFourteen MasseyResearch TauCeti TauCeti.ContCohomology
namespace PhaseSixteen
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 95000
set_option quotPrecheck false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
attribute [local instance] scalarAct scalarCont


variable (D : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep D] (kill : ∀ d : D, p • d = 0)
    (c : D ≃+ ZMod p) (triv : ∀ (g : G) (x : D), D.ρ g x = x)

local notation "A" => zmodRep.{0} G p
local notation "P" => cupPairing (zmodMulPairing p D kill) (show 1+1=2 from rfl)
local notation "flipUp" => (AddEquiv.ulift : ULift.{0} (ZMod p) ≃+ ZMod p)

theorem spanScalar {X : Type} [AddCommGroup X] (f : X →+ ZMod p) (nz : f ≠ 0) :
    Function.Surjective f := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! eq
    exact nz (AddMonoidHom.ext eq)
  intro b
  refine ⟨(b / f x).val • x, ?_⟩
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ hx]

variable [CompactSpace G] [TotallyDisconnectedSpace G]
theorem localSurj (hd : DualityHypotheses p D) (a : cohomology A 1) (ha : a ≠ 0) :
    Function.Surjective (P a) := by
  have inj := (bijective_zmodMulPairing_tTop hd kill (show 1+1=2 from rfl)).1
  have tr : Function.Injective hd.tTop :=
    ((hd.t ⊤).bijective.comp (bijective_cohomologyRes_top D 2)).1
  have nz : hd.tTop.comp (bilinAddHom P a) ≠ 0 := by
    intro h
    apply ha
    apply inj
    dsimp only
    rw [h]
    change 0 = hd.tTop.comp (bilinAddHom P 0)
    rw [map_zero]; exact AddMonoidHom.ext (fun _ => (map_zero hd.tTop).symm)
  intro z
  obtain ⟨y,hy⟩ := spanScalar _ nz (hd.tTop z)
  exact ⟨y,tr hy⟩

include triv in
theorem cupCochain (x : cocycles A 1) (y : cocycles D 1) :
    ∃ w : cocycles D 2,
      historicalPi D 2 w = P (historicalPi A 1 x) (historicalPi D 1 y) ∧
      ∀ g h, c (cochainOf D (cocycleι D 2 w) ![g,h]) =
        (charsOfCycles A flipUp (fun _ _ => rfl) x).val g * (charsOfCycles D c triv y).val h := by
  let μ := zmodMulPairing p D kill
  let n : 1+1=2 := rfl
  refine ⟨HomologicalComplex.cyclesMap (cochainsMap μ) 2 (cupCocycles n x y),
    (cupPairing_cohomologyπ μ n x y).symm, ?_⟩
  intro g h
  rw [cochainOf_cocycleι_cyclesMap_cupCocycles μ n x y, triv]
  have hl : (fun i : Fin 1 => (![g,h] : Fin 2 → G) ⟨i,by omega⟩) = ![g] := by funext i; fin_cases i;rfl
  have hr : (fun i : Fin 1 => (![g,h] : Fin 2 → G) ⟨1+i.val,by omega⟩) = ![h] := by funext i; fin_cases i;rfl
  rw [hl,hr]
  let a := (charsOfCycles A flipUp (fun _ _ => rfl) x).val g
  let b := cochainOf D (cocycleι D 1 y) ![h]
  have eq := congrArg c (zmodMulPairing_tmul p D kill a b)
  rw [map_zsmul,zsmul_eq_mul] at eq
  have hc : ((ZMod.cast a : ℤ) : ZMod p) = a := by simp
  rw [hc] at eq
  exact eq
end
end PhaseSixteen
open TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] {p : ℕ} [Fact p.Prime]
local instance scalarAction (H : Type) [Group H] : DistribMulAction H (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : H →* AddMonoid.End (ZMod p))
local instance scalarCont (H : Type) [Group H] [TopologicalSpace H] : ContinuousSMul H (ZMod p) := ⟨continuous_snd⟩
/-- Cup product with a nonzero character in either specified slot is onto scalar H².
A scalar H² class is represented here by a continuous cocycle modulo a continuous coboundary. -/
def localTateCup (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (a : scalarChars p L), a≠0 → ∀ z : Z2 L (ZMod p), ∀ right : Bool,
    ∃ (x : scalarChars p L) (b : L → ZMod p), Continuous b ∧ ∀ g h,
      z.val (g,h)=(if right then x.val g*a.val h else a.val g*x.val h)+(b h-b (g*h)+b g)
end
end MasseyResearch
open GroundTheory.ProfCoh CategoryTheory PhaseThirteen PhaseFourteen MasseyResearch TauCeti TauCeti.ContCohomology
namespace PhaseSixteen
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 95000
set_option quotPrecheck false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
attribute [local instance] scalarAct scalarCont

variable [CompactSpace G] [TotallyDisconnectedSpace G]
  (D : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep D] (kill : ∀ d : D, p • d = 0)
  (c : D ≃+ ZMod p) (triv : ∀ (g : G) (x : D), D.ρ g x = x)
local notation "A" => zmodRep.{0} G p
local notation "flipUp" => (AddEquiv.ulift : ULift.{0} (ZMod p) ≃+ ZMod p)

include kill c triv in
theorem scalarCup (hd : DualityHypotheses p D) : localTateCup G p := by
  intro a ha z right
  obtain ⟨x,hx⟩ := charsOnto A flipUp (fun _ _ => rfl) a
  have nz : historicalPi A 1 x ≠ 0 :=
    fun h => ha (hx.symm.trans ((charsBoundaries A flipUp (fun _ _ => rfl) x).mp h))
  obtain ⟨w,hw⟩ := liftTwo D c triv z
  obtain ⟨b,hb⟩ := localSurj D kill hd _ nz (historicalPi D 2 w)
  obtain ⟨y,rfl⟩ := projectionOnto D b
  obtain ⟨u,hu,prod⟩ := cupCochain D kill c triv x y
  obtain ⟨f,cf,df⟩ := primitive D c triv (w-u) (by rw [map_sub,hu,hb,sub_self])
  let t := charsOfCycles D c triv y
  have base (g h : G) : z.val (g,h) = a.val g * t.val h + (f h - f (g*h) + f g) := by
    have he := df g h
    rw [map_sub] at he
    change c (cochainOf D (cocycleι D 2 w) ![g,h] - cochainOf D (cocycleι D 2 u) ![g,h]) = _ at he
    rw [map_sub,hw,prod,hx] at he
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
  cases right
  · exact ⟨t,f,cf,base⟩
  · refine ⟨-t,fun g => f g - a.val g * t.val g,cf.sub (a.property.1.mul t.property.1),?_⟩
    intro g h
    change z.val (g,h) = -t.val g * a.val h + _
    dsimp only
    rw [base,a.property.2,t.property.2]
    ring

attribute [local instance 2000] Rep.hV2
include kill in
theorem scalarZero (hd : DualityHypotheses p D) (ht : ∀ x : D.ρ.invariants, x = 0)
    (z : H2 G (ZMod p)) : z = 0 := by
  have van (x : cohomology D 0) : x = 0 := by
    rw [← H0Iso_inv_hom_apply D x,ht ((H0Iso D).hom.hom x),map_zero]
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨w,hw⟩ := liftTwo A flipUp (fun _ _ => rfl) t
  have hz : historicalPi A 2 w = 0 := by
    apply (bijective_zmodMulPairing_tTop hd kill (show 2+0=2 from rfl)).1
    apply AddMonoidHom.ext
    intro q
    rw [van q,map_zero,map_zero]
  obtain ⟨f,cf,hf⟩ := primitive A flipUp (fun _ _ => rfl) w hz
  apply H2pi_eq_zero_iff.mpr
  exact mem_B2_iff'.mpr ⟨f,cf,fun g h => (hf g h).symm.trans (hw g h)⟩
end
end PhaseSixteen
#check @PhaseSixteen.spanScalar
#print axioms PhaseSixteen.spanScalar
#check @PhaseSixteen.localSurj
#print axioms PhaseSixteen.localSurj
#check @PhaseSixteen.cupCochain
#print axioms PhaseSixteen.cupCochain
#check @MasseyResearch.localTateCup
#print axioms MasseyResearch.localTateCup
#check @PhaseSixteen.scalarCup
#print axioms PhaseSixteen.scalarCup
#check @PhaseSixteen.scalarZero
#print axioms PhaseSixteen.scalarZero
