import Lift17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false



open Matrix TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
    {n : ℕ} {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ)
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
abbrev rowSpace := BlockSpace D (quotientN n)
variable (F : Z1 G (InternalHom G (rowSpace D) (ZMod p)))
def twistedRow (g : G) (j : Positions n) := (F.val g).toAddMonoidHom (g • blockBasis D (quotientN n) j)

theorem twistedRowContinuous (j : Positions n) : Continuous (fun g => twistedRow D F g j) := by
  let eval : InternalHom G (rowSpace D) (ZMod p) × rowSpace D → ZMod p := fun z => z.1.toAddMonoidHom z.2
  exact (continuous_of_discreteTopology (f:=eval)).comp ((mem_Z1_iff.mp F.property).1.prodMk
    (continuous_id.smul (continuous_const (y:=blockBasis D (quotientN n) j))))

theorem twistedRowMul (g h : G) (j : Positions n) (hj : j∈(quotientN n).indices) :
    twistedRow D F (g*h) j=twistedRow D F g j + twistedRow D F h j+
      ∑ k ∈ Finset.Ioo 0 j, twistedRow D F g k * D.entry k j h := by
  let v := blockBasis D (quotientN n) j
  let u : rowSpace D →+ ZMod p := (F.val g).toAddMonoidHom.comp ((blockRep D (quotientN n) g).toAddMonoidHom)
  have law := (mem_Z1_iff.mp F.property).2 g h
  have eq := congrArg (fun z : InternalHom G (rowSpace D) (ZMod p) => z.toAddMonoidHom ((g*h) • v)) law
  change twistedRow D F (g*h) j = (F.val h).toAddMonoidHom (g⁻¹ • ((g*h) • v)) +
    (F.val g).toAddMonoidHom ((g*h) • v) at eq
  rw [mul_smul,inv_smul_smul] at eq
  change twistedRow D F (g*h) j = twistedRow D F h j + u (h • v) at eq
  have exp := blockBasisAction D (quotientN n) (by simp [quotientN]) h ⟨j,hj⟩
  change h • v = _ at exp
  rw [eq,exp,map_add,map_sum]
  have term (k : Positions n) : u (D.entry k j h • blockBasis D (quotientN n) k) =
      twistedRow D F g k * D.entry k j h := by
    rw [ZMod.map_smul u,smul_eq_mul,mul_comm];rfl
  simp_rw [term];rw [show u (blockBasis D (quotientN n) j)=twistedRow D F g j from rfl]
  abel

variable (hn : 3≤n)
def modifiedEntry (c : ZMod p) (i j : Positions n) (g : G) :=
  D.entry i j g + (if i=0 ∧ j∈(quotientN n).indices then c*twistedRow D F g j else 0)

theorem firstRowRealization (c : ZMod p)
    (first : ∀ g, twistedRow D F g (⟨1,by omega⟩ : Positions n)=0) :
    ∃ E : DefiningSystem G (ZMod p) n χ, E.entry=modifiedEntry D F c := by
  classical
  refine ⟨⟨modifiedEntry D F c,?_,?_,?_,?_⟩,rfl⟩
  · intro i j;unfold modifiedEntry;split_ifs
    · exact (D.continuous_entry _ _).add (continuous_const.mul (twistedRowContinuous D F j))
    · simpa using D.continuous_entry i j
  · intro i;funext g;unfold modifiedEntry;rw [D.entry_castSucc_succ];split_ifs with eq
    · have pos : i.succ=(⟨1,by omega⟩ : Positions n) := Fin.ext (by
        have := congrArg Fin.val eq.1;change i.val=0 at this;change i.val+1=1;omega)
      rw [pos,first,mul_zero,add_zero]
    · rw [add_zero]
  · intro i j lt nc g h
    have interior (m : Positions n) (hm : m∈Finset.Ioo i j) : m≠0 :=
      (Fin.pos_iff_ne_zero.mp ((Fin.zero_le i).trans_lt (Finset.mem_Ioo.mp hm).1))
    by_cases iz : i=0
    · subst i
      have hj : j∈(quotientN n).indices := Finset.mem_Ioo.mpr ⟨lt,lt_of_le_of_ne (Fin.le_last _) (fun e => nc ⟨rfl,e⟩)⟩
      have ex (m) (hm : m∈Finset.Ioo 0 j) :
          modifiedEntry D F c 0 m g * modifiedEntry D F c m j h =
          D.entry 0 m g * D.entry m j h + c*(twistedRow D F g m * D.entry m j h) := by
        have hm' : m∈(quotientN n).indices := Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hm).1,(Finset.mem_Ioo.mp hm).2.trans_le (Fin.le_last _)⟩
        simp only [modifiedEntry,hm',interior m hm,true_and,ite_true,false_and,ite_false,add_zero];ring
      rw [Finset.sum_congr rfl ex,Finset.sum_add_distrib,← Finset.mul_sum]
      simp only [modifiedEntry,true_and,hj,ite_true,D.entry_mul _ _ lt nc,twistedRowMul _ _ _ _ _ hj];ring
    · have ex (m) (hm : m∈Finset.Ioo i j) : modifiedEntry D F c i m g * modifiedEntry D F c m j h =
            D.entry i m g * D.entry m j h := by simp [modifiedEntry,iz,interior m hm]
      rw [Finset.sum_congr rfl ex];simp [modifiedEntry,iz,D.entry_mul i j lt nc]
  · intro i j bad;funext g
    have no : ¬(i=0 ∧ j∈(quotientN n).indices) := by
      rintro ⟨rfl,hj⟩;obtain ⟨l,r⟩ := Finset.mem_Ioo.mp hj
      rcases bad with le|⟨_,e,_⟩
      · exact l.not_ge le
      · exact r.ne e
    simp [modifiedEntry,no,D.entry_eq_zero i j bad]
end
end MasseyResearch




open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ) (hn : 3≤n)
def actualGamma := (prefixDual (p:=p) (sequenceZM D hn)).explicitDelta0 (rowIdentity (G:=G) (p:=p))
variable {J : Type} {L : J → Type} [∀ j,Group (L j)] [∀ j,TopologicalSpace (L j)] [∀ j,IsTopologicalGroup (L j)]
    (φ : ∀ j,L j →ₜ* G)
    (f : Z1 G (InternalHom G (smallRow D hn) (ZMod p)))
theorem localPrefixImage
    (lines : ∀ j, ∃ m : ℕ, localRestrictionOne (φ j) (H1pi _ _ f)=m • localRestrictionOne (φ j) (actualGamma D hn)) :
    explicitCoeff1 G _ (InternalHom.precomp G (sequenceZM D hn).projDistribMulActionHom)
      continuous_of_discreteTopology (H1pi _ _ f) ∈ shaOne φ _ := by
  let S := prefixDual (p:=p) (sequenceZM D hn)
  let π := explicitCoeff1 G _ S.inclDistribMulActionHom continuous_of_discreteTopology
  have kill : π (actualGamma D hn)=0 := by
    change actualGamma D hn ∈ π.ker
    rw [show π.ker = S.explicitDelta0.range from S.explicitLongExact_H1A.symm]
    exact ⟨rowIdentity,rfl⟩
  apply AddSubgroup.mem_iInf.mpr;intro j
  obtain ⟨m,eq⟩ := lines j
  have hz := pushPreservesOne S.inclDistribMulActionHom (φ j) (H1pi _ _ f-m • actualGamma D hn)
    (by rw [map_sub,map_nsmul,eq,sub_self])
  change localRestrictionOne (φ j) (π (_-_))=0 at hz
  rwa [map_sub,map_nsmul,kill,nsmul_zero,sub_zero] at hz
theorem includedBasis (j : (quotientM n hn).indices) :
    (sequenceWQ D hn).incl (blockBasis D (quotientM n hn) j.val)=blockBasis D (quotientN n) j.val := by
  funext k
  change (if h : k.val∈(quotientM n hn).indices then (if k.val=j.val then 1 else 0) else 0)=(if k.val=j.val then 1 else 0)
  split_ifs with h eq eq <;> try rfl
  exact (h (eq ▸ j.property)).elim
theorem correctionOnW (F : Z1 G (InternalHom G (rowSpace D) (ZMod p)))
    (proj : ∀ g, (F.val g).toAddMonoidHom.comp (sequenceWQ D hn).incl=(f.val g).toAddMonoidHom)
    (g : G) (j : (quotientM n hn).indices) :
    twistedRow D F g j.val=(f.val g).toAddMonoidHom (g • blockBasis D (quotientM n hn) j.val) := by
  unfold twistedRow
  rw [← includedBasis D hn j,← (sequenceWQ D hn).incl_equivariant]
  exact DFunLike.congr_fun (proj g) _
def firstIndex17 : (quotientM n hn).indices := ⟨⟨1,by omega⟩,Finset.mem_Ioo.mpr ⟨by change (0:ℕ)<1;decide,by
  change 1<n-1;omega⟩⟩
theorem firstFixed (g : G) : g • blockBasis D (quotientM n hn) (firstIndex17 hn).val =
    blockBasis D (quotientM n hn) (firstIndex17 hn).val := by
  rw [blockBasisAction D _ (by simp [quotientM]) g (firstIndex17 hn)]
  have em : Finset.Ioo (0:Positions n) (firstIndex17 hn).val=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr;intro j h
    obtain ⟨l,r⟩ := Finset.mem_Ioo.mp h
    change 0<j.val at l;change j.val<1 at r;omega
  rw [em,Finset.sum_empty,add_zero]
theorem realizedNormalizedRow
    (lines : ∀ j, ∃ m : ℕ, localRestrictionOne (φ j) (H1pi _ _ f)=m • localRestrictionOne (φ j) (actualGamma D hn))
    (hasse : ∀ x : shaTwo φ (InternalHom G (ZMod p) (ZMod p)), x.val=0)
    (normalized : ∀ g, (f.val g).toAddMonoidHom (blockBasis D (quotientM n hn) (firstIndex17 hn).val)=0)
    (c : ZMod p) :
    ∃ (E : DefiningSystem G (ZMod p) n χ) (F : Z1 G (InternalHom G (rowSpace D) (ZMod p))),
      E.entry=modifiedEntry D F c ∧ ∀ g, (F.val g).toAddMonoidHom.comp (sequenceWQ D hn).incl=(f.val g).toAddMonoidHom := by
  obtain ⟨F,proj⟩ := liftActualPrefix D hn φ f (localPrefixImage D hn φ f lines) hasse
  obtain ⟨E,he⟩ := firstRowRealization D F hn c (fun g => by
    change twistedRow D F g (firstIndex17 hn).val=0
    rw [correctionOnW D hn f F proj g (firstIndex17 hn),firstFixed,normalized])
  exact ⟨E,F,he,proj⟩
end
end MasseyResearch



open TauCeti TauCeti.ContCohomology Matrix
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ) (hn : 3≤n)
def zeroIndex17 : (prefixM n hn).indices := ⟨0,Finset.mem_Iio.mpr (by change 0<n-1;omega)⟩
def coordFirst17 : BlockSpace D (prefixM n hn) →+ ZMod p where
  toFun v := v (zeroIndex17 hn)
  map_zero' := rfl
  map_add' _ _ := rfl
theorem coordFirst17Split (r : ZMod p) : coordFirst17 D hn ((sequenceZM D hn).incl r)=r := by
  change Pi.single (M:=fun _ : (prefixM n hn).indices => ZMod p) (zeroIndex17 hn) r (zeroIndex17 hn)=r
  simp
def actualRow (g : G) : smallRow D hn →+ ZMod p where
  toFun w := ∑ j : (quotientM n hn).indices, D.entry 0 j.val g * w j
  map_zero' := by change (∑ j : (quotientM n hn).indices, D.entry 0 j.val g * (0:ZMod p))=0;simp
  map_add' x y := by change (∑ j : (quotientM n hn).indices, D.entry 0 j.val g * (x j+y j))=_;simp only [mul_add,Finset.sum_add_distrib]
theorem actualRowAction (g : G) (v : BlockSpace D (prefixM n hn)) :
    coordFirst17 D hn (g • v)=coordFirst17 D hn v+actualRow D hn g ((sequenceZM D hn).proj v) := by
  let inc : (quotientM n hn).indices ⊆ (prefixM n hn).indices := fun _ h => Finset.mem_Iio.mpr (Finset.mem_Ioo.mp h).2
  let k := zeroIndex17 hn
  let a (j : (prefixM n hn).indices) := blockMatrix D (prefixM n hn) g k j * v j
  change (∑ j, a j)=v k+∑ j : (quotientM n hn).indices, D.entry 0 j.val g*v (includeIndex inc j)
  have eq (j : (prefixM n hn).indices) : a j=(if j=k then v k else 0)+(if j=k then 0 else a j) := by
    by_cases h : j=k
    · subst j;simp [a,(blockUnitriangular D _ g).2 k]
    · simp [h]
  rw [Finset.sum_congr rfl (fun j _ => eq j),Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  congr 1
  rw [sumOnSubblock inc (fun j => if j=k then 0 else a j) (by
    intro j hj;have z : j.val=0 := by
      by_contra ne;exact hj (Finset.mem_Ioo.mpr ⟨Fin.pos_iff_ne_zero.mpr ne,Finset.mem_Iio.mp j.property⟩)
    simp [show j=k from Subtype.ext z])]
  apply Finset.sum_congr rfl;intro j _
  have ne : includeIndex inc j≠k := fun h => (Finset.mem_Ioo.mp j.property).1.ne' (congrArg Subtype.val h)
  simp only [ne,ite_false,a,blockMatrix,Matrix.of_apply,Ne.symm ne];rfl 
theorem actualBoundary :
    actualGamma D hn=H1pi _ _ (rowGammaCocycle (sequenceZM D hn) (coordFirst17 D hn)
      (coordFirst17Split D hn) (actualRow D hn) (actualRowAction D hn)) :=
  rowConnectingClass _ _ _ _ _
theorem expandBlockBasis (v : smallRow D hn) :
    (∑ j : (quotientM n hn).indices, v j • blockBasis D (quotientM n hn) j.val)=v := by
  funext k
  change (∑ j : (quotientM n hn).indices, fun i : (quotientM n hn).indices => v j * (if i.val=j.val then 1 else 0)) k=v k
  simp only [Finset.sum_apply,mul_ite,mul_one,mul_zero,Subtype.val_inj]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ h;simp [Ne.symm h]
  · simp
variable (E : DefiningSystem G (ZMod p) n χ) (F : Z1 G (InternalHom G (rowSpace D) (ZMod p))) (c : ZMod p)
    (he : E.entry=modifiedEntry D F c)
include he in
theorem sameQuotientBlock (S : PrefixInterval n) (no : 0∉S.indices) (g : G) :
    blockMatrix E S g=blockMatrix D S g := by
  ext i j
  have nz : i.val≠0 := fun e => no (e ▸ i.property)
  simp [blockMatrix,he,modifiedEntry,nz]
variable (f : Z1 G (InternalHom G (smallRow D hn) (ZMod p)))
    (proj : ∀ g, (F.val g).toAddMonoidHom.comp (sequenceWQ D hn).incl=(f.val g).toAddMonoidHom)
include he proj in
theorem rowDifference (g : G) (v : smallRow D hn) :
    actualRow E hn g v=actualRow D hn g v+c*(f.val g).toAddMonoidHom (g • v) := by
  let u : smallRow D hn →+ ZMod p := {
    toFun := fun w => (f.val g).toAddMonoidHom (g • w)
    map_zero' := by simp
    map_add' := by intro a b;rw [smul_add,map_add] }
  have expand : u (∑ j : (quotientM n hn).indices, v j • blockBasis D (quotientM n hn) j.val)=u v := congrArg u (expandBlockBasis D hn v)
  rw [map_sum] at expand
  simp_rw [ZMod.map_smul u,smul_eq_mul] at expand
  change _ = _+c*u v
  rw [← expand,Finset.mul_sum]
  change (∑ j : (quotientM n hn).indices, E.entry 0 j.val g*v j)=(∑ j : (quotientM n hn).indices, D.entry 0 j.val g*v j)+_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _
  have mem : j.val∈(quotientN n).indices := Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp j.property).1,(Finset.mem_Ioo.mp j.property).2.trans_le (Fin.le_last _)⟩
  simp only [he,modifiedEntry,true_and,mem,ite_true,correctionOnW D hn f F proj g j]
  change (_+c*_)*_= _+c*(_*(f.val g).toAddMonoidHom (g • blockBasis D _ j.val))
  ring
include he proj in
theorem actualGammaDifference (g : G) (v : smallRow D hn) :
    (rowGamma (actualRow E hn) g).toAddMonoidHom v=
    (rowGamma (actualRow D hn) g).toAddMonoidHom v-c*(f.val g).toAddMonoidHom v := by
  have same := sameQuotientBlock D E F c he (quotientM n hn) (by simp [quotientM]) g⁻¹
  change -actualRow E hn g ((blockMatrix E _ g⁻¹).mulVec v)=_
  rw [same]
  change -actualRow E hn g (g⁻¹ • v)=_
  rw [rowDifference D hn E F c he f proj g (g⁻¹ • v)]
  change -(actualRow D hn g (g⁻¹ • v)+c*(f.val g).toAddMonoidHom (g • g⁻¹ • v))=
    -actualRow D hn g (g⁻¹ • v)-_
  rw [smul_inv_smul];ring
end
end MasseyResearch




open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B⊆U)
    (e : placeEmbeddings K) {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : GalS K U →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (D : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
abbrev prefixCocycle := rowGammaCocycle (sequenceZM D hn) (coordFirst17 D hn) (coordFirst17Split D hn) (actualRow D hn) (actualRowAction D hn)
theorem boundaryFirstCoordinate (g : GalS K U) :
    ((prefixCocycle D hn).val g).toAddMonoidHom (blockBasis D (quotientM n hn) (firstIndex17 hn).val)=
    -χ ⟨0,by omega⟩ g := by
  change -actualRow D hn g (g⁻¹ • blockBasis D (quotientM n hn) (firstIndex17 hn).val)=_
  rw [firstFixed];congr 1
  change (∑ j : (quotientM n hn).indices, D.entry 0 j.val g*(if j.val=(firstIndex17 hn).val then 1 else 0))=_
  rw [Finset.sum_eq_single (firstIndex17 hn)]
  · simp only [ite_true,mul_one];exact congrFun (D.entry_castSucc_succ ⟨0,by omega⟩) g
  · intro j _ ne;simp [show j.val≠(firstIndex17 hn).val from fun a => ne (Subtype.ext a)]
  · simp
end
end MasseyResearch



open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B⊆U)
    (e : placeEmbeddings K) {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : GalS K U →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (D : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
def firstEvaluation : InternalHom (GalS K U) (smallRow D hn) (ZMod p) →+ ZMod p where
  toFun f := f.toAddMonoidHom (blockBasis D (quotientM n hn) (firstIndex17 hn).val)
  map_zero' := rfl
  map_add' _ _ := rfl
theorem firstEvaluationInvariant (g : GalS K U) (x : InternalHom (GalS K U) (smallRow D hn) (ZMod p)) :
    firstEvaluation D hn (g • x)=firstEvaluation D hn x := by
  change x.toAddMonoidHom (g⁻¹ • blockBasis D (quotientM n hn) (firstIndex17 hn).val)=_
  rw [firstFixed];rfl
end
end MasseyResearch

open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 900000
variable {K : Type} [Field K] [NumberField K] {U : Set (Places K)}
    {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : GalS K U →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (D E : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
    (F : Z1 (GalS K U) (InternalHom (GalS K U) (rowSpace D) (ZMod p)))
    (f : Z1 (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)))
    (c : ZMod p) (he : E.entry=modifiedEntry D F c)
    (proj : ∀ g, (F.val g).toAddMonoidHom.comp (sequenceWQ D hn).incl=(f.val g).toAddMonoidHom)
    {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] (r : L →ₜ* GalS K U)
include he proj in
theorem rowLocalUpdate
    (zero : localRestrictionOne r (H1pi _ _ (prefixCocycle D hn)-c.val • H1pi _ _ f)=0) :
    localRestrictionOne r (actualGamma E hn)=0 := by
  rw [actualBoundary]
  apply (restrictedClassZero r (prefixCocycle E hn)).mpr
  have old : localRestrictionOne r (H1pi _ _ (prefixCocycle D hn - c.val • f))=0 := zero
  obtain ⟨w,hw⟩ := (restrictedClassZero r _).mp old
  let w' : InternalHom (GalS K U) (smallRow E hn) (ZMod p) := InternalHom.of _ w.toAddMonoidHom
  refine ⟨w',fun t => ?_⟩
  apply InternalHom.ext;apply AddMonoidHom.ext;intro v
  have v0 := congrArg (fun z : InternalHom (GalS K U) (smallRow D hn) (ZMod p) => z.toAddMonoidHom v) (hw t)
  change ((prefixCocycle D hn).val (r t)).toAddMonoidHom v - c.val • (f.val (r t)).toAddMonoidHom v =
    w.toAddMonoidHom (((blockMatrix D _ (r t)⁻¹).mulVec v)) - w.toAddMonoidHom v at v0
  change ((prefixCocycle E hn).val (r t)).toAddMonoidHom v =
    w.toAddMonoidHom (((blockMatrix E _ (r t)⁻¹).mulVec v))-w.toAddMonoidHom v
  have same := sameQuotientBlock D E F c he (quotientM n hn) (by simp [quotientM]) (r t)⁻¹
  rw [same];rw [← v0,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,smul_eq_mul]
  exact actualGammaDifference D hn E F c he f proj (r t) v

theorem primeAnnihilatesRow (x : InternalHom (GalS K U) (smallRow D hn) (ZMod p)) : p • x=0 := by
  apply InternalHom.ext;apply AddMonoidHom.ext;intro w
  change p • (x.toAddMonoidHom w)=0
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
def rowPrimeModule : Module (ZMod p) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)) :=
  AddCommGroup.zmodModule (primeAnnihilatesRow D hn)
theorem powerLocalRow (m : ℕ) (z : H1 (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p))) :
    m • localRestrictionOne r z = ((m:ZMod p).val) • localRestrictionOne r z := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective z
  letI := rowPrimeModule D hn
  have eq : m • f=((m:ZMod p).val) • f := by
    apply Subtype.ext;funext g
    change m • f.val g=((m:ZMod p).val) • f.val g
    simp only [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]
  let P := (localRestrictionOne (M:=InternalHom (GalS K U) (smallRow D hn) (ZMod p)) r).comp (H1pi _ _)
  exact ((map_nsmul P m f).symm.trans (congrArg P eq)).trans (map_nsmul P _ f)
end
end MasseyResearch



namespace MasseyResearch
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
theorem localMultipleDifference (g : V) (modp : ∀ k : ℕ, k • g=(k:ZMod p).val • g)
    (k m : ℕ) : ∃ l : ℕ, k • g-m • g=l • g := by
  let l := ((k:ZMod p)-(m:ZMod p)).val
  have eq : ((l+m:ℕ):ZMod p)=(k:ZMod p) := by simp [l]
  exact ⟨l,sub_eq_iff_eq_add.mpr ((modp k).trans (((congrArg (fun z : ZMod p => z.val • g) eq).symm.trans (modp (l+m)).symm).trans (add_nsmul g l m)))⟩
theorem localMultipleInverse (g : V) (modp : ∀ k : ℕ, k • g=(k:ZMod p).val • g)
    (k : ℕ) (nonzero : k • g≠0) :
    g=((k:ZMod p)⁻¹).val • (k • g) := by
  have nz : (k:ZMod p)≠0 := fun eq => nonzero (by rw [modp k,eq];simp)
  let c := (k:ZMod p)⁻¹
  have eq : ((k*c.val:ℕ):ZMod p)=1 := by simp [c,nz]
  rw [← mul_nsmul,modp (k*c.val),eq,ZMod.val_one,one_smul]
end MasseyResearch


#check @MasseyResearch.firstRowRealization
#print axioms MasseyResearch.firstRowRealization
#check @MasseyResearch.actualGamma
#print axioms MasseyResearch.actualGamma
#check @MasseyResearch.localPrefixImage
#print axioms MasseyResearch.localPrefixImage
#check @MasseyResearch.realizedNormalizedRow
#print axioms MasseyResearch.realizedNormalizedRow
#check @MasseyResearch.actualBoundary
#print axioms MasseyResearch.actualBoundary
#check @MasseyResearch.actualGammaDifference
#print axioms MasseyResearch.actualGammaDifference
#check @MasseyResearch.boundaryFirstCoordinate
#print axioms MasseyResearch.boundaryFirstCoordinate
#check @MasseyResearch.rowLocalUpdate
#print axioms MasseyResearch.rowLocalUpdate
#check @MasseyResearch.powerLocalRow
#print axioms MasseyResearch.powerLocalRow
#check @MasseyResearch.localMultipleInverse
#print axioms MasseyResearch.localMultipleInverse
