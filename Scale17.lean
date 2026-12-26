import Tame17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification MasseyResearch
namespace PhaseSixteen
noncomputable section
set_option maxHeartbeats 1400000
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}
  {χ : Fin n → G → ZMod p}
def firstScale (r : ZMod p) (x : Fin n → G → ZMod p) (i : Fin n) (g : G) :=
  if i.val = 0 then r * x i g else x i g

def rowScale (r : ZMod p) (D : DefiningSystem G (ZMod p) n χ) :
    DefiningSystem G (ZMod p) n (firstScale r χ) where
  entry i j g := (if i = 0 then r else 1) * D.entry i j g
  continuous_entry i j := continuous_const.mul (D.continuous_entry i j)
  entry_castSucc_succ i := by
    funext g
    simp only [D.entry_castSucc_succ,firstScale,Fin.ext_iff,Fin.val_castSucc,Fin.val_zero]
    split <;> simp_all
  entry_mul i j lt nc g h := by
    rw [D.entry_mul i j lt nc,mul_add,mul_add,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro m hm
    have ne : m ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) (Finset.mem_Ioo.mp hm).1)
    rw [if_neg ne,one_mul,mul_assoc]
  entry_eq_zero i j bad := by funext g; rw [D.entry_eq_zero i j bad];simp

theorem rowValue (r : ZMod p) (D : DefiningSystem G (ZMod p) n χ) (g h : G) :
    (rowScale r D).value (g,h) = r * D.value (g,h) := by
  rw [DefiningSystem.value_apply,DefiningSystem.value_apply,mul_neg,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro m hm
  have ne : m ≠ 0 := ne_of_gt (Finset.mem_Ioo.mp hm).1
  simp [rowScale,ne,mul_assoc]

theorem zeroScale (r : ZMod p) (ok : MasseyContainsZero χ) :
    MasseyContainsZero (firstScale r χ) := by
  obtain ⟨D,f,hf,eq⟩ := ok
  refine ⟨rowScale r D,fun t => r * f t,continuous_const.mul hf,fun g h => ?_⟩
  rw [rowValue,eq,mul_add,mul_sub]

theorem scaleBack (r : ZMod p) (hr : r ≠ 0) :
    firstScale r⁻¹ (firstScale r χ) = χ := by
  funext i g
  simp only [firstScale]
  split
  · rw [← mul_assoc,inv_mul_cancel₀ hr,one_mul]
  · rfl

theorem zeroScaleIff (r : ZMod p) (hr : r ≠ 0) :
    MasseyContainsZero (firstScale r χ) ↔ MasseyContainsZero χ :=
  ⟨fun ok => by simpa only [scaleBack r hr] using zeroScale r⁻¹ ok,zeroScale r⟩
theorem definedScaleIff (r : ZMod p) (hr : r ≠ 0) :
    MasseyDefined (firstScale r χ) ↔ MasseyDefined χ := by
  constructor
  · rintro ⟨D⟩
    have h : MasseyDefined (firstScale r⁻¹ (firstScale r χ)) := ⟨rowScale r⁻¹ D⟩
    rwa [scaleBack r hr] at h
  · rintro ⟨D⟩
    exact ⟨rowScale r D⟩

variable {K : Type} [Field K] [NumberField K] [DecidableEq (Places K)]
    {B U : Finset (Places K)}
def scaleChars (r : ZMod p) (xs : Fin n → globalChars p K B) (i : Fin n) :=
  if i.val = 0 then r • xs i else xs i

theorem scaleEval (r : ZMod p) (xs : Fin n → globalChars p K B)
    {T : Type} (q : T → GalS K B) :
    (fun i t => (scaleChars r xs i).val (q t)) =
      (fun i t => if i.val = 0 then r * (xs i).val (q t) else (xs i).val (q t)) := by
  funext i t
  unfold scaleChars
  split <;> rfl

theorem scaleStages (r : ZMod p) (hr : r ≠ 0) (xs : Fin n → globalChars p K B)
    (works : stagesWork B U (scaleChars r xs)) : stagesWork B U xs := by
  obtain ⟨h,lift⟩ := works
  refine ⟨h,fun d => ?_⟩
  have base : (fun i => (scaleChars r xs i).val) = firstScale r (fun i => (xs i).val) :=
    scaleEval r xs id
  rw [base,definedScaleIff r hr] at lift
  have raised := lift d
  rw [scaleEval] at raised
  exact (zeroScaleIff (χ:=fun i (g : GalS K U) => (xs i).val (transition K h g)) r hr).mp raised

theorem zeroStage {n : ℕ} (hn : 3≤n) (xs : Fin n → globalChars p K B)
    (zero : xs ⟨0,by omega⟩=0) : stagesWork B B xs := by
  refine ⟨Set.Subset.rfl,fun ⟨D⟩ => ?_⟩
  simp only [transitionSelf]
  have h : firstScale 0 (fun i => (xs i).val) = (fun i => (xs i).val) := by
    funext i g
    unfold firstScale
    split
    · rename_i hi
      rw [show i = ⟨0,by omega⟩ from Fin.ext hi,zero,zero_mul];rfl
    · rfl
  rw [← h]
  refine ⟨rowScale 0 D,fun _ => 0,continuous_const,fun g t => ?_⟩
  rw [rowValue];simp


end
end PhaseSixteen
#check @PhaseSixteen.rowValue
#print axioms PhaseSixteen.rowValue
#check @PhaseSixteen.scaleStages
#print axioms PhaseSixteen.scaleStages
#check @PhaseSixteen.zeroStage
#print axioms PhaseSixteen.zeroStage
