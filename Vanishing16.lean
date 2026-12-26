import Classical16
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
open PhaseSixteen
set_option maxHeartbeats 1600000
noncomputable section
namespace TauCeti.ContCohomology.DefiningSystem
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {R : Type} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} {χ : Fin n → Γ → R}
theorem adjacent_mul (D : DefiningSystem Γ R n χ) (hn : 2 ≤ n) (i : Fin n) (g h : Γ) :
    χ i (g * h) = χ i g + χ i h := by
  have hIoo : Finset.Ioo i.castSucc i.succ = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun m hm ↦ ?_
    rw [Finset.mem_Ioo, Fin.lt_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hm
    omega
  have := D.entry_mul _ _ (Fin.castSucc_lt_succ (i := i))
    (by rintro ⟨h,k⟩; have a := congrArg Fin.val h; have b := congrArg Fin.val k; simp at a b;omega) g h
  rwa [hIoo, Finset.sum_empty, add_zero, D.entry_castSucc_succ] at this
variable (D : DefiningSystem Γ R n χ)
theorem valueCocycle (g h k : Γ) :
    D.value (h,k) - D.value (g*h,k) + D.value (g,h*k) - D.value (g,h) = 0 := by
  let S := Finset.Ioo (0 : Fin (n+1)) (Fin.last n)
  have left (i) (hi : i ∈ S) :
      D.entry 0 i (g*h) = D.entry 0 i g + D.entry 0 i h +
        ∑ m ∈ S, D.entry 0 m g * D.entry m i h := by
    obtain ⟨h0,hl⟩ := Finset.mem_Ioo.mp hi
    rw [D.entry_mul _ _ h0 (fun a => hl.ne a.2)]
    congr 1
    apply Finset.sum_subset (fun m hm => Finset.mem_Ioo.mpr
      ⟨(Finset.mem_Ioo.mp hm).1,lt_trans (Finset.mem_Ioo.mp hm).2 hl⟩)
    intro m hm out
    have le : i ≤ m := le_of_not_gt fun t => out (Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hm).1,t⟩)
    simp [D.entry_eq_zero m i (.inl le)]
  have right (i) (hi : i ∈ S) :
      D.entry i (Fin.last n) (h*k) = D.entry i (Fin.last n) h + D.entry i (Fin.last n) k +
        ∑ m ∈ S, D.entry i m h * D.entry m (Fin.last n) k := by
    obtain ⟨h0,hl⟩ := Finset.mem_Ioo.mp hi
    rw [D.entry_mul _ _ hl (fun a => h0.ne' a.1)]
    congr 1
    apply Finset.sum_subset (fun m hm => Finset.mem_Ioo.mpr
      ⟨lt_trans h0 (Finset.mem_Ioo.mp hm).1,(Finset.mem_Ioo.mp hm).2⟩)
    intro m hm out
    have le : m ≤ i := le_of_not_gt fun t => out (Finset.mem_Ioo.mpr ⟨t,(Finset.mem_Ioo.mp hm).2⟩)
    simp [D.entry_eq_zero i m (.inl le)]
  let a := fun i j => D.entry 0 i g * (D.entry i j h * D.entry j (Fin.last n) k)
  simp only [value_apply]
  simp only [← Finset.sum_neg_distrib]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  have cancel : (∑ i ∈ S, ((∑ m ∈ S, a m i) - ∑ m ∈ S, a i m)) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_comm,sub_self]
  refine Eq.trans (Finset.sum_congr rfl ?_) cancel
  intro i hi
  rw [left i hi,right i hi]
  simp only [Finset.sum_mul,Finset.mul_sum,add_mul,mul_add,mul_assoc,a]
  abel

theorem value_mem_Z2 [DistribMulAction Γ R] (htriv : ∀ (g : Γ) (r : R), g • r = r) (E : DefiningSystem Γ R n χ) :
    E.value ∈ Z2 Γ R := by
  constructor
  · apply mem_C2_iff.mpr
    exact (continuous_finsetSum _ (fun i _ =>
      ((E.continuous_entry 0 i).comp continuous_fst).mul ((E.continuous_entry i _).comp continuous_snd))).neg
  · apply funext
    rintro ⟨g,h,k⟩
    rw [d2_apply,htriv]
    exact E.valueCocycle g h k
end TauCeti.ContCohomology.DefiningSystem
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
variable {G : Type} [Group G] [TopologicalSpace G] {R : Type} [CommRing R] [TopologicalSpace R]
variable {n : ℕ} {χ : Fin n → G → R}

theorem zeroEntryVanishing (D : DefiningSystem G R n χ) (t : Fin n) (ht : χ t=0) :
    MasseyContainsZero χ := by
  classical
  let same (i j : Fin (n+1)) : Prop := (j ≤ t.castSucc ∨ t.castSucc < i)
  let a (i j : Fin (n+1)) := if same i j then D.entry i j else 0
  have sum (i j : Fin (n+1)) (g h : G) :
      (∑ m ∈ Finset.Ioo i j, a i m g*a m j h) =
      if same i j then ∑ m ∈ Finset.Ioo i j, D.entry i m g*D.entry m j h else 0 := by
    split_ifs with eq
    · apply Finset.sum_congr rfl;intro m hm
      obtain ⟨him,hmj⟩ := Finset.mem_Ioo.mp hm
      have h1 : same i m := eq.elim (fun e => Or.inl (le_trans hmj.le e)) Or.inr
      have h2 : same m j := eq.elim Or.inl (fun e => Or.inr (lt_trans e him))
      simp [a,h1,h2]
    · apply Finset.sum_eq_zero;intro m hm
      obtain ⟨hi,hj⟩ := not_or.mp eq
      by_cases e : m ≤ t.castSucc
      · have no : ¬same m j := not_or.mpr ⟨hi,not_lt.mpr e⟩
        simp [a,no]
      · have no : ¬same i m := not_or.mpr ⟨e,hj⟩
        simp [a,no]
  let D' : DefiningSystem G R n χ := {
    entry := a
    continuous_entry := fun i j => by dsimp [a];split <;> first | exact D.continuous_entry _ _ | exact continuous_const
    entry_castSucc_succ := fun i => by
      by_cases e : same i.castSucc i.succ
      · simpa only [a,if_pos e] using D.entry_castSucc_succ i
      · have it : i=t := by
          apply Fin.ext; have v := not_or.mp e
          simp only [Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at v;omega
        simp [a,e,it,ht]
    entry_mul := fun i j hij hn g h => by
      rw [sum];by_cases e : same i j
      · simpa [a,e] using D.entry_mul i j hij hn g h
      · simp [a,e]
    entry_eq_zero := fun i j hi => by simp [a,D.entry_eq_zero i j hi] }
  refine ⟨D',0,continuous_const,fun g h => ?_⟩
  have cross : ¬ same 0 (Fin.last n) := by
    dsimp [same];simp only [Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_last,Fin.val_zero];omega
  change -(∑ m ∈ Finset.Ioo (0 : Fin (n+1)) (Fin.last n),a 0 m g*a m (Fin.last n) h)=_
  simp [sum,cross]
end MasseyResearch
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
def lastIndex {n : ℕ} (h : 3≤n) : Fin n := ⟨n-1,by omega⟩
variable {G R : Type} [Group G] [TopologicalSpace G] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {n : ℕ} {χ : Fin n → G → R} (D : DefiningSystem G R n χ) (hn : 3≤n)
    (t : G → R) (ct : Continuous t) (add : ∀ g h, t (g*h)=t g+t h)
def farEntry (i j : Fin (n+1)) : G → R :=
  if i=0 ∧ j=penultimate hn then D.entry i j + t else D.entry i j

theorem interiorTerm (i j m : Fin (n+1)) (hi : i < m) (hj : m < j)
    (nc : ¬(i=0 ∧ j=Fin.last n)) (g h : G) :
    farEntry D hn t i m g * farEntry D hn t m j h=D.entry i m g*D.entry m j h := by
  have right : m≠0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hi)
  have left : ¬(i=0 ∧ m=penultimate hn) := by
    rintro ⟨rfl,rfl⟩;apply nc;refine ⟨rfl,Fin.ext ?_⟩
    have := j.isLt
    change n-1 < j.val at hj;change j.val=n;omega
  simp [farEntry,left,right]

def farRowTwist : DefiningSystem G R n χ where
  entry := farEntry D hn t
  continuous_entry i j := by unfold farEntry;split <;> first | exact (D.continuous_entry _ _).add ct | exact D.continuous_entry _ _
  entry_castSucc_succ i := by
    have no : ¬(i.castSucc=0 ∧ i.succ=penultimate hn) := by
      rintro ⟨e,f⟩;have a:=congrArg Fin.val e;have b:=congrArg Fin.val f
      change i.val=0 at a;change i.val+1=n-1 at b;omega
    simpa only [farEntry,if_neg no] using D.entry_castSucc_succ i
  entry_eq_zero i j bad := by
    have no : ¬(i=0 ∧ j=penultimate hn) := by
      rintro ⟨rfl,rfl⟩;rcases bad with b|b
      · change n-1≤0 at b;omega
      · have e:=congrArg Fin.val b.2.1;change n-1=n at e;omega
    simpa only [farEntry,if_neg no] using D.entry_eq_zero i j bad
  entry_mul i j hij nc g h := by
    have sums : (∑ m ∈ Finset.Ioo i j,farEntry D hn t i m g*farEntry D hn t m j h)=
        ∑ m ∈ Finset.Ioo i j,D.entry i m g*D.entry m j h := by
      apply Finset.sum_congr rfl;intro m hm
      exact interiorTerm D hn t i j m (Finset.mem_Ioo.mp hm).1 (Finset.mem_Ioo.mp hm).2 nc g h
    rw [sums];unfold farEntry;split
    · simp only [Pi.add_apply,add,D.entry_mul i j hij nc];abel
    · exact D.entry_mul i j hij nc g h

theorem farRowTwistValue (g h : G) :
    (farRowTwist D hn t ct add).value (g,h) = D.value (g,h)-t g*χ (lastIndex hn) h := by
  classical
  let j := penultimate hn
  have mem : j ∈ Finset.Ioo (0 : Fin (n+1)) (Fin.last n) := by
    apply Finset.mem_Ioo.mpr;change 0<n-1 ∧ n-1<n;omega
  have adj : D.entry j (Fin.last n) = χ (lastIndex hn) := by
    have e : (lastIndex hn).succ=Fin.last n := Fin.ext (by change n-1+1=n;omega)
    rw [← e,show j=(lastIndex hn).castSucc from Fin.ext rfl];exact D.entry_castSucc_succ _
  have atTerm (m : Fin (n+1)) (hm : m ∈ Finset.Ioo 0 (Fin.last n)) :
      farEntry D hn t 0 m g*farEntry D hn t m (Fin.last n) h =
      D.entry 0 m g*D.entry m (Fin.last n) h + (if m=j then t g*χ (lastIndex hn) h else 0) := by
    have nz := (Finset.mem_Ioo.mp hm).1.ne'
    by_cases e : m=j
    · subst m;have z : penultimate hn≠0 := nz
      simp [farEntry,j,z,Pi.add_apply,add_mul,← adj]
    · simp [farEntry,nz,e,show m ≠ penultimate hn from e]
  change -(∑ m ∈ Finset.Ioo (0 : Fin (n+1)) (Fin.last n),farEntry D hn t 0 m g*farEntry D hn t m (Fin.last n) h)=_
  rw [Finset.sum_congr rfl atTerm,Finset.sum_add_distrib]
  simp [DefiningSystem.value,mem,sub_eq_add_neg,add_comm]
end MasseyResearch
namespace MasseyResearch
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def vanishingAt (G : Type) [Group G] [TopologicalSpace G] :=
  ∀ n, 3≤n → ∀ χ : Fin n → G → ZMod p, MasseyDefined χ → MasseyContainsZero χ
end
end MasseyResearch
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩

/-- Any prescribed system can be corrected at its penultimate first-row entry
when its last character is nonzero. The remaining case splits at a zero entry. -/
theorem vanishingFromCup (h : localTateCup G p) : vanishingAt p G := by
  intro n hn χ ds
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨D⟩ := ds
  by_cases h0 : χ (lastIndex hn) = 0
  · exact zeroEntryVanishing D _ h0
  let a : scalarChars p G := ⟨χ (lastIndex hn), D.continuous_adjacent _, D.adjacent_mul (by omega) _⟩
  have ha : a ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  let z : Z2 G (ZMod p) := ⟨D.value,D.value_mem_Z2 (fun _ _ => rfl)⟩
  obtain ⟨x,b,cb,hb⟩ := h a ha z true
  refine ⟨farRowTwist D hn x.val x.property.1 x.property.2,b,cb,?_⟩
  intro g k
  rw [farRowTwistValue]
  have ht : D.value (g,k) = x.val g * χ (lastIndex hn) k + (b k - b (g*k) + b g) := hb g k
  rw [ht]; abel
theorem allLocalVanishing {K : Type} [Field K] [NumberField K] (v : allPlaces K) :
    vanishingAt p (AbsoluteGaloisGroup (placeField K v)) :=
  vanishingFromCup (allCup v)
end
end MasseyResearch
#check @TauCeti.ContCohomology.DefiningSystem.adjacent_mul
#print axioms TauCeti.ContCohomology.DefiningSystem.adjacent_mul
#check @TauCeti.ContCohomology.DefiningSystem.valueCocycle
#print axioms TauCeti.ContCohomology.DefiningSystem.valueCocycle
#check @TauCeti.ContCohomology.DefiningSystem.value_mem_Z2
#print axioms TauCeti.ContCohomology.DefiningSystem.value_mem_Z2
#check @MasseyResearch.zeroEntryVanishing
#print axioms MasseyResearch.zeroEntryVanishing
#check @MasseyResearch.farRowTwist
#print axioms MasseyResearch.farRowTwist
#check @MasseyResearch.farRowTwistValue
#print axioms MasseyResearch.farRowTwistValue
#check @MasseyResearch.vanishingAt
#print axioms MasseyResearch.vanishingAt
#check @MasseyResearch.vanishingFromCup
#print axioms MasseyResearch.vanishingFromCup
#check @MasseyResearch.allLocalVanishing
#print axioms MasseyResearch.allLocalVanishing

/- THIRD-PARTY NOTICE • MODIFIED SOURCE
This module includes material adapted for the historical Lean environment.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Licensed under Apache 2.0. See NOTICE, LICENSES/TauCeti-Apache-2.0.txt
and provenance.json for the affected source paths and changes.
-/
