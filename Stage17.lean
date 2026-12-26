import Rank17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false


open IsDedekindDomain TauCeti TauCeti.RestrictedRamification
open scoped NumberField
namespace MasseyResearch
variable (K : Type) [Field K] [NumberField K]
variable {B U : Set (Places K)} (h : B ⊆ U)
theorem transitionLocal (v : Places K) (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (g : AbsoluteGaloisGroup (v.adicCompletion K)) :
    transition K h (localToGaloisGroupS K U v τ g) = localToGaloisGroupS K B v τ g :=
  transitionSpec K h (absoluteGaloisGroupMap τ g)
end MasseyResearch


open TauCeti TauCeti.RestrictedRamification
namespace MasseyResearch
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
variable (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
theorem charLocInflate {B U : Set (Places K)} (h : B ⊆ U) (a : globalChars p K B) (v : Places K) :
    charLoc τ U v (pullChar (transition K h) a) = charLoc τ B v a := by
  apply Subtype.ext;funext g;exact congrArg a.val (transitionLocal K h v (τ v) g)

theorem charInflateInjective {B U : Set (Places K)} (h : B ⊆ U) :
    Function.Injective (pullChar (p:=p) (transition K h)) := by
  intro x y e;apply Subtype.ext;funext g
  obtain ⟨t,rfl⟩ := transitionOnto K h g
  exact congrArg (fun z : globalChars p K U => z.val t) e

def localDOne (S : Set (Places K)) (B : Finset (Places K)) :=
  ∀ a b : globalChars p K B, a≠0 → b≠0 →
    {v : Places K | v∈S ∧ v∉B ∧ charLoc τ B v a≠0 ∧ charLoc τ B v b≠0}.Infinite

def localDTwo (S : Set (Places K)) (B : Finset (Places K)) :=
  ∀ a x : globalChars p K B, a≠0 → x ∉ Submodule.span (ZMod p) {a} →
    {v : Places K | v∈S ∧ v∉B ∧ charLoc τ B v a=0 ∧ charLoc τ B v x≠0}.Infinite

theorem fixedDetectionSets [DecidableEq (Places K)] (B : Finset (Places K)) (S : Set (Places K))
    (base : ↑B ⊆ S) [∀ U : Finset (Places K), FiniteDimensional (ZMod p) (globalChars p K U)]
    (a : globalChars p K B) (ha : a≠0) (d2 : localDTwo (p:=p) τ S B)
    (d1 : ∀ U : Finset (Places K), B ⊆ U → ↑U ⊆ S → localDOne (p:=p) τ S U)
    (growth : ∀ (A : Finset (Places K)) q, ↑A ⊆ S → q∈S →
      Module.finrank (ZMod p) (globalChars p K (insert q (B∪A) : Finset _)) ≤
        Module.finrank (ZMod p) (globalChars p K B)+A.card+1) :
    ∃ U : Finset (Places K), B ⊆ U ∧ ↑U ⊆ S ∧ (U \ B).card ≤ 3*Module.finrank (ZMod p) (globalChars p K B) ∧
      ∃ (A : Finset (Places K)) (q : Places K) (T : Finset (Places K)), U=insert q (B∪A)∪T ∧
        ↑A ⊆ {v | v∈S ∧ v∉B} ∧ q∈S ∧ q∉B∪A ∧ detectionKernel (charLoc τ B) A=Submodule.span (ZMod p) {a} ∧
        charLoc τ B q a≠0 ∧ ↑T ⊆ {v | v∈S ∧ v∉insert q (B∪A) ∧ charLoc τ B v a≠0} ∧
        detectionKernel (charLoc (p:=p) τ (insert q (B∪A) : Finset _)) T=⊥ := by
  classical
  apply fixedCharacterBound a ha B S base (charLoc τ B) _ _ (fun U => globalChars p K U)
    (fun U => charLoc τ U) growth _ _ _
  · intro x hx
    obtain ⟨v,vs,vb,va,vx⟩ := (d2 a x ha hx).nonempty
    exact ⟨v,⟨vs,vb⟩,vx,Submodule.span_le.mpr (Set.singleton_subset_iff.mpr va)⟩
  · intro A hA dim
    obtain ⟨v,⟨vs,_,va,_⟩,vf⟩ := (d1 B le_rfl base a a ha ha).exists_notMem_finset (B∪A)
    exact ⟨v,vs,vf,va⟩
  · intro A q hA det hq fresh visible
    let U := insert q (B∪A)
    have incl : B ⊆ U := fun v hv => Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)
    have sub : (U : Set _) ⊆ S := by
      intro v hv;rcases Finset.mem_insert.mp hv with rfl|h
      · exact hq
      · exact (Finset.mem_union.mp h).elim (fun h => base h) (fun h => (hA h).1)
    dsimp only
    intro x hx
    let a' := pullChar (transition K (show (B : Set _) ⊆ U from incl)) a
    have nz : a'≠0 := fun e => ha ((charInflateInjective (p:=p) incl) (e.trans (map_zero _).symm))
    obtain ⟨v,vs,vU,va,vx⟩ := (d1 U incl sub a' x nz hx).nonempty
    exact ⟨v,⟨vs,vU,by rwa [← charLocInflate τ (show (B : Set _) ⊆ U from incl) a v]⟩,vx⟩
  · intro A q T hA hq hf det hit hT eq
    exact ⟨A,q,T,rfl,hA,hq,hf,det,hit,hT,eq⟩
end MasseyResearch



open Matrix TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime]
    {n : ℕ} {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ) (S : PrefixInterval n)
def blockCoord (v : BlockSpace D S) (i : S.indices) : ZMod p := v i
def blockBasis (j : Positions n) : BlockSpace D S := fun i => if i.val=j then 1 else 0

theorem blockBasisAction (noZero : 0∉S.indices) (g : G) (j : S.indices) :
    g • blockBasis D S j.val = blockBasis D S j.val +
      ∑ k ∈ Finset.Ioo (0 : Positions n) j.val, D.entry k j.val g • blockBasis D S k := by
  classical
  funext i
  change (blockMatrix D S g).mulVec (fun a => if a.val=j.val then 1 else 0) i = _
  have basis : (fun a : S.indices => if a.val=j.val then (1:ZMod p) else 0)=Pi.single j 1 := by
    funext a;by_cases h : a=j
    · subst a;simp
    · have hv : a.val≠j.val := fun e => h (Subtype.ext e)
      simp [hv,Pi.single_apply,h,Ne.symm h]
  rw [basis,Matrix.mulVec_single_one]
  change blockMatrix D S g i j = (if i.val=j.val then 1 else 0)+
    (∑ k ∈ Finset.Ioo (0 : Positions n) j.val, D.entry k j.val g • (fun a : S.indices => if a.val=k then (1:ZMod p) else 0)) i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases e : i=j
  · subst j;simp [blockMatrix]
  · have ne : i.val≠j.val := fun h => e (Subtype.ext h)
    simp only [blockMatrix,of_apply,if_neg e,if_neg ne,zero_add]
    split_ifs with h
    · rfl
    · by_cases l : i.val<j.val
      · have hz : i.val=0 := by by_contra q;exact h (Finset.mem_Ioo.mpr ⟨Fin.pos_iff_ne_zero.mpr q,l⟩)
        exact False.elim (noZero (hz ▸ i.property))
      · exact congrFun (D.entry_eq_zero _ _ (Or.inl (le_of_not_gt l))) g
end
end MasseyResearch




open TauCeti TauCeti.ContCohomology Matrix
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime] {n : ℕ} {χ : Fin n → G → ZMod p}
    (D : DefiningSystem G (ZMod p) n χ) {S T : PrefixInterval n} (sub : S.indices⊆T.indices)
def extendVector (lo : ∀ (i : T.indices) (j : S.indices), i.val≤j.val → i.val∈S.indices) :
    BlockSpace D S →+[G] BlockSpace D T where
  toFun := zeroPadding (S:=S) (T:=T) D
  map_zero' := by funext j;simp [zeroPadding];split_ifs <;> rfl
  map_add' x y := by funext j;change (if hj : j.val∈S.indices then x ⟨_,hj⟩+y ⟨_,hj⟩ else 0)=zeroPadding D x j+zeroPadding D y j;simp only [zeroPadding];split_ifs <;> simp
  map_smul' g v := by
    funext i
    change (if hi : i.val∈S.indices then ((blockMatrix D S g).mulVec v) ⟨i.val,hi⟩ else 0)=
      ∑ k : T.indices, blockMatrix D T g i k * zeroPadding D v k
    rw [sumOnSubblock sub _ (fun j hj => by simp [zeroPadding,hj])]
    by_cases hi : i.val∈S.indices
    · rw [dif_pos hi];apply Finset.sum_congr rfl;intro j _
      have eq : blockMatrix D T g i (includeIndex sub j)=blockMatrix D S g ⟨i.val,hi⟩ j := blockSubentry D sub g ⟨i.val,hi⟩ j
      rw [eq];simp [zeroPadding,includeIndex]
    · rw [dif_neg hi];symm;apply Finset.sum_eq_zero;intro j _
      have lt : (includeIndex sub j) < i := lt_of_not_ge (fun e => hi (lo i j e))
      exact mul_eq_zero_of_left ((blockUnitriangular D T g).1 lt) _

end
end MasseyResearch


open TauCeti TauCeti.ContCohomology Matrix
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime] {n : ℕ} {χ : Fin n → G → ZMod p}
    (D : DefiningSystem G (ZMod p) n χ) {S T : PrefixInterval n} (sub : S.indices⊆T.indices)
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
variable (k : T.indices)
def atTop (top : ∀ j : T.indices, j≤k) : BlockSpace D T →+[G] ZMod p where
  toFun v := v k
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' g v := by
    change (∑ j : T.indices, blockMatrix D T g k j * v j)=v k
    rw [Finset.sum_eq_single k,(blockUnitriangular D T g).2 k,one_mul]
    · intro j _ ne;exact mul_eq_zero_of_left ((blockUnitriangular D T g).1 (lt_of_le_of_ne (top j) ne)) _
    · simp

def cutLast (top : ∀ j : T.indices, j≤k) (part : ∀ j : T.indices, j.val∈S.indices ↔ j≠k) :
    DiscreteShortExact G (BlockSpace D S) (BlockSpace D T) (ZMod p) := by
  let incl := extendVector D sub (fun i j le => (part i).mpr (fun eq => by
    have bad : includeIndex sub j=k := le_antisymm (top _) (eq ▸ le)
    exact (part (includeIndex sub j)).mp j.property bad))
  exact {
    incl := incl.toAddMonoidHom
    proj := (atTop D k top).toAddMonoidHom
    incl_equivariant := incl.map_smul
    proj_equivariant := (atTop D k top).map_smul
    incl_injective := by
      intro x y eq;funext j
      have e := congrArg (fun z : BlockSpace D T => z (includeIndex sub j)) eq
      simpa [incl,extendVector,zeroPadding,includeIndex] using e
    proj_surjective := fun v => ⟨Pi.single (M:=fun _ : T.indices => ZMod p) k v,Pi.single_eq_same _ _⟩
    exact := by
      intro y;change y k=0 ↔ ∃ x, zeroPadding D x=y
      constructor
      · intro hz;refine ⟨dropCoordinates D sub y,?_⟩;funext j
        by_cases eq : j=k
        · subst j;simp [zeroPadding,show k.val∉S.indices from fun h => (part k).mp h rfl,hz]
        · simp [zeroPadding,(part j).mpr eq,dropCoordinates,includeIndex]
      · rintro ⟨x,rfl⟩;simp [zeroPadding,show k.val∉S.indices from fun h => (part k).mp h rfl] }

end
end MasseyResearch

open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime] {n : ℕ} {χ : Fin n → G → ZMod p}
    (D : DefiningSystem G (ZMod p) n χ) (hn : 3≤n)
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
def sequenceMN : DiscreteShortExact G (BlockSpace D (prefixM n hn)) (BlockSpace D (prefixN n)) (ZMod p) := by
  have inc : (prefixM n hn).indices ⊆ (prefixN n).indices := by intro j hj;simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢;omega
  have hmem : (penultimate hn : Positions n)∈(prefixN n).indices := by simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff];omega
  apply cutLast D inc ⟨penultimate hn,hmem⟩
  · intro j
    have hj := j.property
    change j.val.val ≤ (penultimate hn : Positions n).val
    simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢ <;> omega
  · intro j
    have hj := j.property
    rw [ne_eq,show (j=⟨penultimate hn,hmem⟩) ↔ j.val.val=(penultimate hn : Positions n).val from ⟨fun eq => eq ▸ rfl,fun eq => Subtype.ext (Fin.ext eq)⟩]
    simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢ <;> omega

def sequenceWQ : DiscreteShortExact G (BlockSpace D (quotientM n hn)) (BlockSpace D (quotientN n)) (ZMod p) := by
  have inc : (quotientM n hn).indices ⊆ (quotientN n).indices := by intro j hj;simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢;omega
  have hmem : (penultimate hn : Positions n)∈(quotientN n).indices := by simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff];omega
  apply cutLast D inc ⟨penultimate hn,hmem⟩
  · intro j
    have hj := j.property
    change j.val.val ≤ (penultimate hn : Positions n).val
    simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢ <;> omega
  · intro j
    have hj := j.property
    rw [ne_eq,show (j=⟨penultimate hn,hmem⟩) ↔ j.val.val=(penultimate hn : Positions n).val from ⟨fun eq => eq ▸ rfl,fun eq => Subtype.ext (Fin.ext eq)⟩]
    simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢ <;> omega

def sequenceZN : DiscreteShortExact G (ZMod p) (BlockSpace D (prefixN n)) (BlockSpace D (quotientN n)) := by
  have inc : (quotientN n).indices ⊆ (prefixN n).indices := by intro j hj;simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢;omega
  have hmem : (0 : Positions n)∈(prefixN n).indices := by simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff];omega
  apply cutFirst D inc ⟨0,hmem⟩
  · intro j
    have hj := j.property
    change (0:ℕ)≤j.val.val
    simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢ <;> omega
  · intro j
    have hj := j.property
    rw [ne_eq,show (j=⟨0,hmem⟩) ↔ j.val.val=(0 : Positions n).val from ⟨fun eq => eq ▸ rfl,fun eq => Subtype.ext (Fin.ext eq)⟩]
    simp only [prefixM,prefixN,quotientM,quotientN,penultimate,Finset.mem_Iio,Finset.mem_Ioo,Fin.lt_def,Fin.le_def,Fin.val_last,Fin.val_zero,Subtype.ext_iff,Ne,Subtype.mk.injEq,Fin.ext_iff] at hj ⊢ <;> omega

end
end MasseyResearch




open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 140000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable (e : placeEmbeddings K) (S : Set (Places K))
theorem restrictBlockMatrix {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] {n : ℕ} [NeZero n]
    (xs : Fin n → scalarChars p G) (D : DefiningSystem G (ZMod p) n (fun i => (xs i).val))
    (r : L →ₜ* G) (S : PrefixInterval n) (g : L) :
    blockMatrix (restrictSystem xs D r) S g=blockMatrix D S (r g) := by
  rfl
theorem blockActionValue {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {χ : Fin n → G → ZMod p}
    (D : DefiningSystem G (ZMod p) n χ) (S : PrefixInterval n) (g : G) (v : BlockSpace D S) :
    g • v=(blockMatrix D S g).mulVec v := rfl
theorem initialPrefixInflates {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] (r : L →ₜ* G) {n : ℕ} [NeZero n] (hn : 3≤n)
    (xs : Fin n → scalarChars p G) (D : DefiningSystem G (ZMod p) n (fun i => (xs i).val)) (g : L)
    (hg : g∈r.ker) (v : BlockSpace (restrictSystem xs D r) (prefixM n hn)) : g • v=v := by
  let S := prefixM n hn
  let v₀ : BlockSpace D S := v
  have eq := (restrictBlockMatrix xs D r S g).trans (congrArg (blockMatrix D S) (show r g=1 from hg))
  exact (blockActionValue (restrictSystem xs D r) S g v).trans
    ((congrArg (fun m : Matrix S.indices S.indices (ZMod p) => m.mulVec v₀) eq).trans
      ((blockActionValue D S 1 v₀).symm.trans (one_smul G v₀)))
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
theorem finiteSelectedPlaces (B : Finset (Places K)) : Finite (ramifiedAndInfinite (K:=K) (↑B)) := by
  let f (j : oldPlaceIndex B) : ramifiedAndInfinite (K:=K) (↑B : Set (Places K)) := match j with
    | .inl v => ⟨.inl v.val,v.property⟩
    | .inr w => ⟨.inr w,trivial⟩
  apply Finite.of_surjective f;intro j;obtain ⟨j,hj⟩ := j;cases j with
  | inl v => exact ⟨.inl ⟨v,hj⟩,rfl⟩
  | inr w => exact ⟨.inr w,rfl⟩
variable (U : Set (Places K))
end
end MasseyResearch
#check @MasseyResearch.transitionLocal
#print axioms MasseyResearch.transitionLocal
#check @MasseyResearch.charLocInflate
#print axioms MasseyResearch.charLocInflate
#check @MasseyResearch.charInflateInjective
#print axioms MasseyResearch.charInflateInjective
#check @MasseyResearch.fixedDetectionSets
#print axioms MasseyResearch.fixedDetectionSets
#check @MasseyResearch.blockBasisAction
#print axioms MasseyResearch.blockBasisAction
#check @MasseyResearch.extendVector
#print axioms MasseyResearch.extendVector
#check @MasseyResearch.cutLast
#print axioms MasseyResearch.cutLast
#check @MasseyResearch.sequenceMN
#print axioms MasseyResearch.sequenceMN
#check @MasseyResearch.sequenceWQ
#print axioms MasseyResearch.sequenceWQ
#check @MasseyResearch.sequenceZN
#print axioms MasseyResearch.sequenceZN
#check @MasseyResearch.initialPrefixInflates
#print axioms MasseyResearch.initialPrefixInflates
#check @MasseyResearch.finiteSelectedPlaces
#print axioms MasseyResearch.finiteSelectedPlaces
