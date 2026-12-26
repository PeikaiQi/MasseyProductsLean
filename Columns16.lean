import Vanishing16
open TauCeti TauCeti.ContCohomology TauCeti.RestrictedRamification
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 140000
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M W : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W] [DistribMulAction G W] [ContinuousSMul G W]
    {J : Type} {L : J → Type} [∀ j, Group (L j)] [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
    (φ : ∀ j, L j →ₜ* G)

variable {Z X Y : Type} [AddCommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z] [DistribMulAction G Z] [ContinuousSMul G Z]
    [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X] [DistribMulAction G X] [ContinuousSMul G X]
    [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] [DistribMulAction G Y] [ContinuousSMul G Y]
theorem separationFromAdjointSha {p : ℕ} (E : DiscreteShortExact G Z M W) (d : X →+[G] Y)
    (PM : shaTwo φ M ≃+ (shaOne φ Y →+ ZMod p)) (PW : shaTwo φ W ≃+ (shaOne φ X →+ ZMod p))
    (adjoint : ∀ (s : shaTwo φ M) (a : shaOne φ X), PW (pushShaTwo φ E.projDistribMulActionHom s) a =
      PM s (pushShaOne φ d a))
    (onto : Function.Surjective (pushShaOne φ d)) (z : H2 G Z)
    (loc : ∀ j, localRestrictionTwo (φ j) (explicitCoeff2 G Z E.inclDistribMulActionHom continuous_of_discreteTopology z)=0) :
    explicitCoeff2 G Z E.inclDistribMulActionHom continuous_of_discreteTopology z=0 := by
  let y := explicitCoeff2 G Z E.inclDistribMulActionHom continuous_of_discreteTopology z
  let s : shaTwo φ M := ⟨y,AddSubgroup.mem_iInf.mpr loc⟩
  have e : pushShaTwo φ E.projDistribMulActionHom s=0 := by
    apply Subtype.ext
    change explicitCoeff2 G M E.projDistribMulActionHom continuous_of_discreteTopology
        (explicitCoeff2 G Z E.inclDistribMulActionHom continuous_of_discreteTopology z) = 0
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [explicitCoeff2_mk,explicitCoeff2_mk,← (H2pi G W).map_zero]
    apply congrArg (H2pi G W)
    apply Subtype.ext
    funext a
    exact (E.exact (E.incl (c.val a))).mpr ⟨_,rfl⟩
  have pm : PM s=0 := by
    ext b
    obtain ⟨a,rfl⟩ := onto b
    rw [← adjoint,e,map_zero];rfl
  exact congrArg Subtype.val (PM.injective (pm.trans PM.map_zero.symm))

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [DecidableEq (Places K)]
local instance (G : Type) [Group G] : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable (e : placeEmbeddings K)
variable (U : Set (Places K))
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (D : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
theorem preparedSeparation (pair : prefixGlobalPairing e U D hn)
    (onto : Function.Surjective (pushShaOne (selectedLoc e U) (projectedDual (ZMod p) (sequenceZM D hn))))
    (z : H2 (GalS K U) (ZMod p))
    (loc : ∀ j, localRestrictionTwo (selectedLoc e U j) (explicitCoeff2 _ _ (sequenceZM D hn).inclDistribMulActionHom continuous_of_discreteTopology z)=0) :
    explicitCoeff2 _ _ (sequenceZM D hn).inclDistribMulActionHom continuous_of_discreteTopology z=0 := by
  obtain ⟨PM,PW,adj⟩ := pair
  exact separationFromAdjointSha (selectedLoc e U) (sequenceZM D hn) _ PM PW adj onto z loc
end
end MasseyResearch
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : Type} [Field R] [TopologicalSpace R] [DiscreteTopology R] {n : ℕ} {χ : Fin n → G → R}

theorem lastColumnSolution (D : DefiningSystem G R n χ) (hn : 3 ≤ n)
    (z : Fin (n+1) → G → R) (cont : ∀ i, Continuous (z i))
    (lastChar : ∀ i : Fin n, i.succ=Fin.last n → z i.castSucc = χ i)
    (law : ∀ i < Fin.last n, ∀ g h, z i (g*h) = z i g+z i h+
      ∑ m ∈ Finset.Ioo i (Fin.last n), D.entry i m g*z m h) : MasseyContainsZero χ := by
  classical
  let a (i j : Fin (n+1)) := if j=Fin.last n ∧ i≠0 ∧ i<j then z i else D.entry i j
  have interior (i m : Fin (n+1)) (hm : m<Fin.last n) : a i m=D.entry i m := by simp [a,hm.ne]
  have endcol (m : Fin (n+1)) (h0 : m≠0) (hm : m<Fin.last n) : a m (Fin.last n)=z m := by simp [a,h0,hm]
  let E : DefiningSystem G R n χ := {
    entry := a
    continuous_entry := fun i j => by dsimp [a];split <;> first | exact cont _ | exact D.continuous_entry _ _
    entry_castSucc_succ := fun i => by dsimp [a];split <;> rename_i e
                                       · exact lastChar i e.1
                                       · exact D.entry_castSucc_succ i
    entry_eq_zero := fun i j hj => by
      dsimp [a];split
      · rename_i e;rcases hj with hi|hi
        · exact False.elim (e.2.2.not_ge hi)
        · exact False.elim (e.2.1 hi.1)
      · exact D.entry_eq_zero _ _ hj
    entry_mul := fun i j hij nc g h => by
      by_cases eq : j=Fin.last n
      · subst j
        have h0 : i ≠ 0 := fun e => nc ⟨e,rfl⟩
        rw [endcol _ h0 hij,law i hij]
        congr 1;apply Finset.sum_congr rfl;intro m hm
        obtain ⟨lt1,lt2⟩ := Finset.mem_Ioo.mp hm
        rw [interior _ _ lt2,endcol _ (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) lt1)) lt2]
      · have lt := Fin.lt_last_iff_ne_last.mpr eq
        rw [interior i j lt,D.entry_mul i j hij nc]
        congr 1;apply Finset.sum_congr rfl;intro m hm
        rw [interior _ _ ((Finset.mem_Ioo.mp hm).2.trans lt),interior _ _ lt] }
  refine ⟨E,z 0,cont 0,fun g h => ?_⟩
  have pos : (0 : Fin (n+1)) < Fin.last n := by change 0<n;omega
  have e := law 0 pos g h
  have eq : (∑ m ∈ Finset.Ioo (0 : Fin (n+1)) (Fin.last n),
      a 0 m g*a m (Fin.last n) h) = ∑ m ∈ Finset.Ioo (0 : Fin (n+1)) (Fin.last n), D.entry 0 m g*z m h := by
    apply Finset.sum_congr rfl;intro m hm
    obtain ⟨h0,hl⟩ := Finset.mem_Ioo.mp hm
    rw [interior _ _ hl,endcol _ h0.ne' hl]
  change -(∑ m ∈ Finset.Ioo (0 : Fin (n+1)) (Fin.last n), a 0 m g*a m (Fin.last n) h)=_
  rw [eq];linear_combination e


end MasseyResearch
open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R : Type}
    [Field R] [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction G R] [ContinuousSMul G R]
    (triv : ∀ (g : G) (r : R), g • r=r)
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (iZ : R →+[G] M)
    {n : ℕ} [NeZero n] {χ : Fin n → G → R} (D : DefiningSystem G R n χ) (hn : 3≤n)
    (coord : Fin (n+1) → M →+ R)
include hn in
theorem cornerImageVanishing
    (axis : ∀ k r, coord k (iZ r) = if k=0 then r else 0)
    (last : ∀ i : Fin n, i.succ=Fin.last n → coord i.castSucc=0)
    (matrix : ∀ i < Fin.last n, ∀ g v, coord i (g • v) = coord i v+
       ∑ m ∈ Finset.Ioo i (Fin.last n), D.entry i m g*coord m v)
    (hz : explicitCoeff2 G R iZ continuous_of_discreteTopology
      (H2pi G R ⟨D.value,D.value_mem_Z2 triv⟩)=0) : MasseyContainsZero χ := by
  let c : Z2 G R := ⟨D.value,D.value_mem_Z2 triv⟩
  change explicitCoeff2 G R iZ continuous_of_discreteTopology (c : H2 G R)=0 at hz
  rw [explicitCoeff2_mk,H2pi_eq_zero_iff,mem_B2_iff'] at hz
  obtain ⟨v,cv,dv⟩ := hz
  have val (g h) : g • v h - v (g*h)+v g = iZ (D.value (g,h)) := dv g h
  let z k g := D.entry k (Fin.last n) g + coord k (v g)
  apply lastColumnSolution D hn z
  · intro k;exact (D.continuous_entry _ _).add (continuous_of_discreteTopology.comp cv)
  · intro i e;funext g;dsimp only [z];rw [last i e,AddMonoidHom.zero_apply,add_zero,← e,D.entry_castSucc_succ]
  · intro k hk g h
    have ev := congrArg (coord k) (val g h)
    rw [map_add,map_sub,matrix k hk,axis] at ev
    dsimp only [z];simp_rw [mul_add,Finset.sum_add_distrib]
    by_cases e : k=0
    · subst k
      have corner := D.entry_eq_zero 0 (Fin.last n) (Or.inr ⟨rfl,rfl,by omega⟩)
      simp only [corner,Pi.zero_apply,zero_add,ite_true,DefiningSystem.value] at ev ⊢
      linear_combination -ev
    · rw [if_neg e] at ev
      have d := D.entry_mul k (Fin.last n) hk (fun t => e t.1) g h
      linear_combination d-ev
end MasseyResearch


open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {p : ℕ} [Fact p.Prime] {R : Type} [Field R] [TopologicalSpace R] [DiscreteTopology R]
  [DistribMulAction G R] [ContinuousSMul G R] (triv : ∀ (g : G) (a : R), g • a=a)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]
def placePrimitive (φ : H →ₜ* G) (y : H × H → M) : Prop :=
  ∃ f : H → M, Continuous f ∧ ∀ g h, φ g • f h-f (g*h)+f g=y (g,h)

theorem localRestriction_zero (φ : H →ₜ* G) (z : Z2 G M)
    (loc : placePrimitive φ (fun b => z.val (φ b.1,φ b.2))) :
    localRestrictionTwo φ (H2pi G M z)=0 := by
  letI := restrictAction M φ
  letI : ContinuousSMul H M := ⟨(continuous_smul (M:=G) (X:=M)).comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  change explicitMap2 G M H M φ (AddMonoidHom.id M) continuous_id (fun _ _ => rfl) (z : H2 G M)=0
  rw [explicitMap2_mk,H2pi_eq_zero_iff,mem_B2_iff']
  exact loc

variable {n : ℕ} [NeZero n] {χ : Fin n → G → ZMod p}
  [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)]
  (trivial : ∀ (g : G) (a : ZMod p), g • a=a)
  (iZ : ZMod p →+[G] M) (D : DefiningSystem G (ZMod p) n χ) (hn : 3≤n)
  (coord : Fin (n+1) → M →+ ZMod p)
  {J : Type} {L : J → Type} [∀ j, Group (L j)] [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
  (φ : ∀ j, L j →ₜ* G)
def localColumnEquation (j : J) (t : scalarChars p (L j)) :=
  placePrimitive (φ j) (fun b => iZ (D.value (φ j b.1,φ j b.2) - t.val b.1*χ (lastIndex hn) (φ j b.2)))

end MasseyResearch
open Matrix TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} [NeZero n] {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ) (hn : 3≤n)
def zeroInM : (prefixM n hn).indices := ⟨0,Finset.mem_Iio.mpr (by change 0<n-1;omega)⟩
def firstCoord : BlockSpace D (prefixM n hn) →+ ZMod p where
  toFun v := v (zeroInM hn)
  map_zero' := rfl
  map_add' _ _ := rfl
theorem firstCoordSplit (r : ZMod p) : firstCoord D hn ((sequenceZM D hn).incl r)=r := by
  change Pi.single (M:=fun _ : (prefixM n hn).indices => ZMod p) (zeroInM hn) r (zeroInM hn)=r
  simp
def prefixCoordinate (j : Positions n) : BlockSpace D (prefixM n hn) →+ ZMod p where
  toFun v := if h : j∈(prefixM n hn).indices then v ⟨j,h⟩ else 0
  map_zero' := by split_ifs <;> rfl
  map_add' x y := by split_ifs <;> first | rfl | exact (zero_add _).symm
theorem coordAt (i : (prefixM n hn).indices) (v : BlockSpace D (prefixM n hn)) : prefixCoordinate D hn i.val v=v i := by
  change (if h : i.val∈(prefixM n hn).indices then v ⟨_,h⟩ else 0)=_;rw [dif_pos i.property]
theorem prefixAxis (k : Positions n) (s : ZMod p) :
    prefixCoordinate D hn k ((sequenceZM D hn).incl s)=if k=0 then s else 0 := by
  by_cases hz : k=0
  · subst k;rw [if_pos rfl];exact (coordAt D hn (zeroInM hn) _).trans (firstCoordSplit D hn s)
  · rw [if_neg hz];change (if h : k∈(prefixM n hn).indices then Pi.single (M:=fun _ : (prefixM n hn).indices => ZMod p) (zeroInM hn) s ⟨k,h⟩ else 0)=0
    split_ifs with h
    · exact Pi.single_eq_of_ne (fun eq => hz (congrArg Subtype.val eq)) _
    · rfl
theorem lastCoordZero (i : Fin n) (h : i.succ=Fin.last n) : prefixCoordinate D hn i.castSucc=0 := by
  ext v;have eq : i.castSucc=penultimate hn := Fin.ext (by have t:=congrArg Fin.val h;change i.val+1=n at t;change i.val=n-1;omega)
  change (if hh : i.castSucc∈(prefixM n hn).indices then v ⟨_,hh⟩ else 0)=0
  rw [dif_neg (by simp [eq,prefixM])]
theorem prefixActionCoordinates (i : Positions n) (hi : i < Fin.last n) (g : G) (v : BlockSpace D (prefixM n hn)) :
    prefixCoordinate D hn i (g • v)=prefixCoordinate D hn i v+
      ∑ j ∈ Finset.Ioo i (Fin.last n), D.entry i j g*prefixCoordinate D hn j v := by
  classical
  by_cases mem : i ∈ (prefixM n hn).indices
  · let k : (prefixM n hn).indices := ⟨i,mem⟩
    change (if h : i∈(prefixM n hn).indices then ((blockMatrix D _ g).mulVec v) ⟨i,h⟩ else 0)=_
    rw [dif_pos mem]
    change (∑ j : (prefixM n hn).indices, blockMatrix D _ g k j*v j)=_
    have term (j : (prefixM n hn).indices) : blockMatrix D _ g k j*v j=
        (if j=k then v k else 0)+ D.entry i j.val g*v j := by
      by_cases eq : j=k
      · subst j;simp [blockMatrix,k, D.entry_eq_zero i i (Or.inl le_rfl)]
      · simp [blockMatrix,eq,Ne.symm eq,k]
    rw [Finset.sum_congr rfl (fun j _ => term j),Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have atI : prefixCoordinate D hn i v=v k := by change (if h : i∈(prefixM n hn).indices then v ⟨i,h⟩ else 0)=_;rw [dif_pos mem]
    rw [atI];congr 1
    apply Finset.sum_bij_ne_zero (fun j _ _ => j.val)
    · intro j _ nz;apply Finset.mem_Ioo.mpr;constructor
      · by_contra! le;exact nz (by rw [D.entry_eq_zero i j.val (Or.inl le)];simp)
      · exact (Finset.mem_Iio.mp j.property).trans_le (Fin.le_last _)
    · intro _ _ _ _ _ _ eq;exact Subtype.ext eq
    · intro j _ nz
      have hj : j∈(prefixM n hn).indices := by by_contra no;exact nz (by simp [prefixCoordinate,no])
      exact ⟨⟨j,hj⟩,Finset.mem_univ _,by simpa [prefixCoordinate,hj] using nz,rfl⟩
    · intro j _ _;simp [prefixCoordinate,j.property]
  · have hz (j : Positions n) (le : i≤j) : j∉(prefixM n hn).indices :=
      fun m => mem (Finset.mem_Iio.mpr (le.trans_lt (Finset.mem_Iio.mp m)))
    simp [prefixCoordinate,mem];symm;apply Finset.sum_eq_zero;intro j hj
    rw [dif_neg (hz j (Finset.mem_Ioo.mp hj).1.le)]
theorem lastZeroPrimitive (r : L →ₜ* G) (zero : ∀ g, χ (lastIndex hn) (r g)=0) :
    placePrimitive r (fun b => (sequenceZM D hn).incl (D.value (r b.1,r b.2))) := by
  let u (g : L) : BlockSpace D (prefixM n hn) := fun j => -D.entry j.val (Fin.last n) (r g)
  have coord (j : Positions n) (hj : j < Fin.last n) (g : L) :
      prefixCoordinate D hn j (u g) = -D.entry j (Fin.last n) (r g) := by
    by_cases m : j∈(prefixM n hn).indices
    · simp [prefixCoordinate,m,u]
    · have eq : j=(lastIndex hn).castSucc := Fin.ext (by
        have a := not_lt.mp (fun hj => m (Finset.mem_Iio.mpr hj))
        change n-1≤j.val at a;change j.val<n at hj;change j.val=n-1;omega)
      have last : (lastIndex hn).succ=Fin.last n := Fin.ext (by change n-1+1=n;omega)
      change (if h : j∈(prefixM n hn).indices then _ else 0)=_
      rw [dif_neg m,eq,← last,D.entry_castSucc_succ,zero,neg_zero]
  refine ⟨u,continuous_pi (fun j => ((D.continuous_entry _ _).comp r.continuous).neg),fun g h => ?_⟩
  funext k
  have pos := (Finset.mem_Iio.mp k.property).trans_le (Fin.le_last _)
  change (r g • u h-u (g*h)+u g) k=((sequenceZM D hn).incl (D.value (r g,r h))) k
  refine (coordAt D hn k (r g • u h-u (g*h)+u g)).symm.trans (Eq.trans ?_ (coordAt D hn k ((sequenceZM D hn).incl (D.value (r g,r h)))))
  rw [map_add,map_sub,prefixActionCoordinates D hn k.val pos,coord _ pos,coord _ pos,coord _ pos,prefixAxis,map_mul]
  have sum : (∑ j ∈ Finset.Ioo k.val (Fin.last n), D.entry k.val j (r g)*prefixCoordinate D hn j (u h))=
      ∑ j ∈ Finset.Ioo k.val (Fin.last n), D.entry k.val j (r g)*(-D.entry j (Fin.last n) (r h)) :=
    Finset.sum_congr rfl (fun j hj => congrArg (D.entry k.val j (r g)*·) (coord j (Finset.mem_Ioo.mp hj).2 h))
  rw [sum];simp only [mul_neg,Finset.sum_neg_distrib]
  by_cases eq : k.val=0
  · rw [if_pos eq,eq,D.entry_eq_zero 0 (Fin.last n) (Or.inr ⟨rfl,rfl,by omega⟩)]
    simp [DefiningSystem.value]
  · rw [if_neg eq,D.entry_mul _ _ pos (fun t => eq t.1)];ring
end
end MasseyResearch


open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {p : ℕ} [Fact p.Prime] {R : Type} [Field R] [TopologicalSpace R] [DiscreteTopology R]
  [DistribMulAction G R] [ContinuousSMul G R] (triv : ∀ (g : G) (a : R), g • a=a)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

variable {n : ℕ} [NeZero n] {χ : Fin n → G → ZMod p}
  [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)]
  (trivial : ∀ (g : G) (a : ZMod p), g • a=a)
  (iZ : ZMod p →+[G] M) (D : DefiningSystem G (ZMod p) n χ) (hn : 3≤n)
  (coord : Fin (n+1) → M →+ ZMod p)
  {J : Type} {L : J → Type} [∀ j, Group (L j)] [∀ j, TopologicalSpace (L j)] [∀ j, IsTopologicalGroup (L j)]
  (φ : ∀ j, L j →ₜ* G)
include trivial in
theorem adjustedAdmissibleColumn (axis : ∀ k r, coord k (iZ r) = if k=0 then r else 0)
    (last : ∀ i : Fin n, i.succ=Fin.last n → coord i.castSucc=0)
    (matrix : ∀ i < Fin.last n, ∀ g v, coord i (g • v)=coord i v+
      ∑ m ∈ Finset.Ioo i (Fin.last n), D.entry i m g*coord m v)
    (T : Set J) (allowed : scalarChars p G → Prop)
    (approximation : ∀ a : (j : T) → scalarChars p (L j.val), ∃ t : scalarChars p G, allowed t ∧ ∀ j : T, pullChar (φ j.val) t=a j)
    (atPlaces : ∀ j ∈ T, ∃ t, localColumnEquation iZ D hn φ j t)
    (away : ∀ j ∉ T, ∀ t, allowed t → localColumnEquation iZ D hn φ j (pullChar (φ j) t))
    (separate : ∀ z : H2 G (ZMod p), (∀ j, localRestrictionTwo (φ j) (explicitCoeff2 G _ iZ continuous_of_discreteTopology z)=0) →
      explicitCoeff2 G _ iZ continuous_of_discreteTopology z=0) : MasseyContainsZero χ := by
  classical
  choose a ha using fun j : T => atPlaces j.val j.property
  obtain ⟨t,hallowed,ht⟩ := approximation a
  let E := farRowTwist D hn t.val t.property.1 t.property.2
  apply cornerImageVanishing trivial iZ E hn coord axis last
  · intro i hi g v
    rw [matrix i hi]
    congr 1;apply Finset.sum_congr rfl;intro m hm
    by_cases e : i=0 ∧ m=penultimate hn
    · have lj : (lastIndex hn).succ=Fin.last n := Fin.ext (by change n-1+1=n;omega)
      have em : m=(lastIndex hn).castSucc := e.2.trans (Fin.ext rfl)
      rw [em,last _ lj,AddMonoidHom.zero_apply,mul_zero,mul_zero]
    · change _=farEntry D hn t.val i m g*_;rw [farEntry,if_neg e]
  · apply separate;intro j
    let z : Z2 G (ZMod p) := ⟨E.value,E.value_mem_Z2 trivial⟩
    change localRestrictionTwo (φ j) (explicitCoeff2 G _ iZ continuous_of_discreteTopology (z : H2 G (ZMod p)))=0
    rw [explicitCoeff2_mk];apply localRestriction_zero
    have loc : localColumnEquation iZ D hn φ j (pullChar (φ j) t) := by
      by_cases hj : j∈T
      · rw [ht ⟨j,hj⟩];exact ha ⟨j,hj⟩
      · exact away j hj t hallowed
    obtain ⟨f,cf,hf⟩ := loc
    refine ⟨f,cf,fun g h => ?_⟩
    change _=iZ (E.value (φ j g,φ j h))
    rw [farRowTwistValue]
    exact hf g h

end MasseyResearch
namespace PhaseSixteen
open MasseyResearch GroundTheory.Global NumberField
attribute [local instance] scalarAct scalarCont
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)]
    (e : placeEmbeddings K.1) (par : Odd p ∨ IsTotallyComplex K.1) (h : hasRoots K.1 p)
    (V : Finset (Places K.1)) (above : primesOverP K.1 p ⊆ V)
    {n : ℕ} (hn : 3≤n) {χ : Fin n → GalS K.1 V → ZMod p} (D : DefiningSystem (GalS K.1 V) (ZMod p) n χ)
include par h above in
theorem preparedAt [NeZero n] (onto : Function.Surjective (pushShaOne (selectedLoc e (↑V)) (projectedDual (ZMod p) (sequenceZM D hn))))
    (t : scalarChars p (GalS K.1 V))
    (loc : ∀ j, localColumnEquation (sequenceZM D hn).inclDistribMulActionHom D hn (selectedLoc e (↑V)) j
       (pullChar (selectedLoc e (↑V) j) t)) :
    MasseyContainsZero χ := by
  have pair := ((classicalAt e par h).2.2 V above).2 n hn χ D
  exact adjustedAdmissibleColumn (fun _ _ => rfl) (sequenceZM D hn).inclDistribMulActionHom D hn
    (prefixCoordinate D hn) (selectedLoc e (↑V)) (prefixAxis D hn) (lastCoordZero D hn)
    (prefixActionCoordinates D hn) ∅ (fun x => x=t)
    (fun _ => ⟨t,rfl,fun j => False.elim j.property⟩)
    (fun _ hj => False.elim hj) (fun j _ x eq => eq ▸ loc j)
    (preparedSeparation e (↑V) D hn pair onto)
end PhaseSixteen
#check @MasseyResearch.separationFromAdjointSha
#print axioms MasseyResearch.separationFromAdjointSha
#check @MasseyResearch.preparedSeparation
#print axioms MasseyResearch.preparedSeparation
#check @MasseyResearch.lastColumnSolution
#print axioms MasseyResearch.lastColumnSolution
#check @MasseyResearch.cornerImageVanishing
#print axioms MasseyResearch.cornerImageVanishing
#check @MasseyResearch.localRestriction_zero
#print axioms MasseyResearch.localRestriction_zero
#check @MasseyResearch.localColumnEquation
#print axioms MasseyResearch.localColumnEquation
#check @MasseyResearch.prefixAxis
#print axioms MasseyResearch.prefixAxis
#check @MasseyResearch.prefixActionCoordinates
#print axioms MasseyResearch.prefixActionCoordinates
#check @MasseyResearch.lastZeroPrimitive
#print axioms MasseyResearch.lastZeroPrimitive
#check @MasseyResearch.adjustedAdmissibleColumn
#print axioms MasseyResearch.adjustedAdmissibleColumn
#check @PhaseSixteen.preparedAt
#print axioms PhaseSixteen.preparedAt
