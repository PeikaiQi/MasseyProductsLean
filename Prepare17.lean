import Local17
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

namespace MasseyResearch
open TauCeti TauCeti.ContCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : ℕ} [Fact p.Prime] [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)]
    {n : ℕ} {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ) (S : PrefixInterval n)

theorem finiteRowHOne [Finite (scalarChars p G)]
    (triv : ∀ (g : G) (t : ZMod p), g • t = t) :
    Finite (H1 G (InternalHom G (BlockSpace D S) (ZMod p))) := by
  classical
  let V := BlockSpace D S
  let M := InternalHom G (BlockSpace D S) (ZMod p)
  let P (m : ℕ) (v : V) := ∀ i : S.indices, m ≤ i.val.val → v i = 0
  let Z (m : ℕ) := {f : Z1 G M // ∀ (v : V), P m v → ∀ g, (f.val g).toAddMonoidHom v = 0}
  have step (m : ℕ) (ih : Finite (Z (m+1))) : Finite (Z m) := by
    let W := {v : V // P (m+1) v}
    let E (f : Z m) (v : W) : scalarChars p G := ⟨fun g => (f.val.val g).toAddMonoidHom v.val,
      (continuous_of_discreteTopology (f:=fun z : M => z.toAddMonoidHom v.val)).comp
        (mem_Z1_iff.mp f.val.property).1, by
          intro x y
          dsimp only
          rw [(mem_Z1_iff.mp f.val.property).2]
          change x • (f.val.val y).toAddMonoidHom (x⁻¹ • v.val)+(f.val.val x).toAddMonoidHom v.val=_
          have eq := f.property _ (PhaseSixteen.lower D S m v.val v.property x⁻¹) y
          rw [map_sub] at eq
          rw [triv,sub_eq_zero.mp eq,add_comm]⟩
    let R (f : Z m) : Set.range E := ⟨E f,f,rfl⟩
    have onto : Function.Surjective R := by
      rintro ⟨y,f,rfl⟩
      exact ⟨f,rfl⟩
    let s := Function.surjInv onto
    have eq (f : Z m) : E (s (R f)) = E f := congrArg Subtype.val (Function.surjInv_eq onto (R f))
    let t (f : Z m) : Z (m+1) := ⟨f.val - (s (R f)).val,by
      intro v hv g
      change (f.val.val g).toAddMonoidHom v - ((s (R f)).val.val g).toAddMonoidHom v = 0
      exact sub_eq_zero.mpr (congrArg (fun y : scalarChars p G => y.val g) (congrFun (eq f) ⟨v,hv⟩)).symm⟩
    apply Finite.of_injective (fun f : Z m => (R f,t f))
    intro a b h
    have h1 : R a = R b := congrArg Prod.fst h
    have h2 : a.val - (s (R a)).val = b.val - (s (R b)).val :=
      congrArg (fun x : Set.range E × Z (m+1) => x.2.val) h
    rw [h1] at h2
    exact Subtype.ext (add_right_cancel (show a.val + -(s (R b)).val = b.val + -(s (R b)).val by simpa only [sub_eq_add_neg] using h2))
  have top : Finite (Z (n+1)) := by
    haveI : Subsingleton (Z (n+1)) := ⟨by
      intro a b
      apply Subtype.ext; apply Subtype.ext; funext g
      apply InternalHom.ext; apply AddMonoidHom.ext; intro v
      have hv : P (n+1) v := fun i hi => False.elim (Nat.not_le_of_lt i.val.isLt hi)
      exact (a.property v hv g).trans (b.property v hv g).symm⟩
    infer_instance
  have down (i m : ℕ) (sum : m+i=n+1) : Finite (Z m) := by
    induction i generalizing m with
    | zero => rw [show m = n+1 by omega];exact top
    | succ i ih => exact step m (ih (m+1) (by omega))
  haveI : Finite (Z 0) := down (n+1) 0 (by omega)
  haveI : Finite (Z1 G M) := Finite.of_injective (fun f : Z1 G M => (⟨f,by
    intro v hv g
    have hv0 : v=0 := funext (fun i => hv i (Nat.zero_le _))
    rw [hv0,map_zero]⟩ : Z 0)) (fun _ _ h => congrArg Subtype.val h)
  exact Finite.of_surjective (H1pi G M) QuotientAddGroup.mk_surjective
end MasseyResearch


open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 4800000
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B⊆U)
    (e : placeEmbeddings K) {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : GalS K U →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (D : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
/-- Manuscript Lemma 8.7 (rr:lem:first-row). Equality of connecting cocycles is
expressed by evaluation in the common coordinates of W. -/
theorem arithmeticFirstRow
    (old : ∀ g ∈ (transition K h).ker, ∀ v : BlockSpace D (prefixM n hn), g • v=v)
    (f : Z1 (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)))
    (lines : ∀ j, ∃ m : ℕ, localRestrictionOne (selectedLoc e U j) (H1pi _ _ f)=m • localRestrictionOne (selectedLoc e U j) (actualGamma D hn))
    (hasse : ∀ x : shaTwo (selectedLoc e U) (InternalHom (GalS K U) (ZMod p) (ZMod p)), x.val=0)
    (normalized : ∀ g, (f.val g).toAddMonoidHom (blockBasis D (quotientM n hn) (firstIndex17 hn).val)=0)
    (c : ZMod p) :
    ∃ (E : DefiningSystem (GalS K U) (ZMod p) n χ) (F : Z1 (GalS K U) (InternalHom (GalS K U) (rowSpace D) (ZMod p))),
      E.entry=modifiedEntry D F c ∧
      (∀ g, (F.val g).toAddMonoidHom.comp (sequenceWQ D hn).incl=(f.val g).toAddMonoidHom) ∧
      (∀ g, blockMatrix E (quotientN n) g=blockMatrix D (quotientN n) g) ∧
      (∀ g v, ((prefixCocycle E hn).val g).toAddMonoidHom v=
        ((prefixCocycle D hn).val g).toAddMonoidHom v-c*(f.val g).toAddMonoidHom v) ∧
      (∀ g∈(transition K h).ker, blockMatrix E (prefixM n hn) g=blockMatrix D (prefixM n hn) g) := by
  obtain ⟨E,F,he,proj⟩ := realizedNormalizedRow D hn (selectedLoc e U) f lines hasse normalized c
  have hz := prefixInertiaDescent h e D hn f old (localPrefixImage D hn (selectedLoc e U) f lines)
  exact ⟨E,F,he,proj,sameQuotientBlock D E F c he _ (by simp [quotientN]),
    actualGammaDifference D hn E F c he f proj,samePrefixOnKernel h D hn f E F c he proj hz⟩
end
end MasseyResearch





open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 4800000
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B⊆U)
    (e : placeEmbeddings K) {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : GalS K U →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (D : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
theorem arithmeticNormalize (A : Finset (Places K)) (sub : (A:Set _)⊆U) (a : globalChars p K B)
    (detect : detectionKernel (charLoc (fun v => e (.inl v)) B) A=Submodule.span (ZMod p) {a})
    (adj : ∀ g, χ ⟨0,by omega⟩ g=a.val (transition K h g))
    (old : ∀ g∈(transition K h).ker, ∀ v : BlockSpace D (prefixM n hn), g • v=v)
    (f : Z1 (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)))
    (lines : ∀ j, ∃ m : ℕ, localRestrictionOne (selectedLoc e U j) (H1pi _ _ f)=m • localRestrictionOne (selectedLoc e U j) (actualGamma D hn)) :
    ∃ m : ℕ, ∀ g, firstEvaluation D hn ((f-m • prefixCocycle D hn).val g)=0 := by
  let ε := firstEvaluation D hn
  let x := projectedCharacter ε (firstEvaluationInvariant D hn) f
  have z := prefixInertiaDescent h e D hn f old (localPrefixImage D hn (selectedLoc e U) f lines)
  obtain ⟨b,hb⟩ := pullCharRange (transition K h) (transitionQuotient h) x (by
    intro g hg;change ε (f.val g)=0;rw [z g hg,map_zero])
  have get (g) : b.val (transition K h g)=ε (f.val g) := congrArg (fun t : globalChars p K U => t.val g) hb
  have mem : b∈detectionKernel (charLoc (fun v => e (.inl v)) B) A := by
    apply (Submodule.mem_iInf _).mpr;intro v;apply (Submodule.mem_iInf _).mpr;intro hv
    have az : charLoc (fun v => e (.inl v)) B v a=0 := by
      have mema : a∈detectionKernel (charLoc (fun v => e (.inl v)) B) A := detect ▸ Submodule.subset_span (Set.mem_singleton _)
      exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp mema v) hv
    let j : ramifiedAndInfinite U := ⟨Sum.inl v,sub hv⟩
    obtain ⟨m,hm⟩ := lines j
    rw [actualBoundary] at hm
    obtain ⟨w,hw⟩ := representativeOfLocalMultiple (selectedLoc e U j) f (prefixCocycle D hn) m hm
    apply Subtype.ext;funext g
    let r := localToGaloisGroupS K U v (e (.inl v))
    have za : a.val (transition K h (r g))=0 := (congrArg a.val (transitionLocal K h v _ g)).trans
      (congrArg (fun s : newLocalChars (p:=p) v => s.val g) az)
    change b.val (localToGaloisGroupS K B v (e (.inl v)) g)=0
    refine (congrArg b.val (transitionLocal K h v (e (.inl v)) g).symm).trans ((get (r g)).trans ?_)
    have hp := congrArg ε (hw g)
    change ε (f.val (r g))=_ at hp
    rw [hp,map_sub,map_add,map_nsmul,firstEvaluationInvariant,add_sub_cancel_right]
    change m • ((prefixCocycle D hn).val (r g)).toAddMonoidHom _=0
    rw [boundaryFirstCoordinate,adj,za,neg_zero,nsmul_zero]
  rw [detect] at mem
  have memneg : -b ∈ Submodule.span (ZMod p) {a} := Submodule.neg_mem _ mem
  obtain ⟨m,hm⟩ := spanSingletonAsMultiples.mp memneg
  refine ⟨m,fun g => ?_⟩
  change ε (f.val g-m • (prefixCocycle D hn).val g)=0
  rw [map_sub,map_nsmul,← get,sub_eq_zero]
  change b.val (transition K h g)=m • ((prefixCocycle D hn).val g).toAddMonoidHom _
  rw [boundaryFirstCoordinate,adj]
  have he : -b.val (transition K h g)=m • a.val (transition K h g) := congrArg (fun z : globalChars p K B => z.val (transition K h g)) hm
  rw [smul_neg,← he,neg_neg]
end
end MasseyResearch



open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 4800000
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B⊆U)
    (e : placeEmbeddings K) {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : GalS K U →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (D : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
variable [Fintype (ramifiedAndInfinite U)]
def boundarySupport : Finset (ramifiedAndInfinite U) := by
  classical
  exact Finset.univ.filter (fun j => localRestrictionOne (selectedLoc e U j) (actualGamma D hn)≠0)
theorem inSupport (j : ramifiedAndInfinite U) : j∈boundarySupport e D hn ↔ localRestrictionOne (selectedLoc e U j) (actualGamma D hn)≠0 := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
variable (A : Finset (Places K)) (sub : (A:Set _)⊆U) (a : globalChars p K B)
    (detect : detectionKernel (charLoc (fun v => e (.inl v)) B) A=Submodule.span (ZMod p) {a})
    (adj : ∀ g, χ ⟨0,by omega⟩ g=a.val (transition K h g))
    (old : ∀ g∈(transition K h).ker, ∀ v : BlockSpace D (prefixM n hn), g • v=v)
    (hasse : ∀ x : shaTwo (selectedLoc e U) (InternalHom (GalS K U) (ZMod p) (ZMod p)), x.val=0)
abbrev prefixH := H1 (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p))
def reducePrefix := ∀ x : prefixH D hn,
  (∀ j, ∃ m : ℕ, localRestrictionOne (selectedLoc e U j) x=m • localRestrictionOne (selectedLoc e U j) (actualGamma D hn)) →
  ∃ m : ℕ, x-m • actualGamma D hn∈arithmeticShaOne U e
theorem shiftedLocalLine (j : ramifiedAndInfinite U) (z g : prefixH D hn) (k m : ℕ)
    (eq : localRestrictionOne (selectedLoc e U j) z=k • localRestrictionOne (selectedLoc e U j) g) :
    ∃ l : ℕ, localRestrictionOne (selectedLoc e U j) (z-m • g)=l • localRestrictionOne (selectedLoc e U j) g := by
  let r := selectedLoc e U j
  letI := restrictAction (InternalHom (GalS K U) (smallRow D hn) (ZMod p)) r
  let P := localRestrictionOne (M:=InternalHom (GalS K U) (smallRow D hn) (ZMod p)) r
  obtain ⟨l,hl⟩ := localMultipleDifference (p:=p) (P g) (fun i => powerLocalRow D hn r i g) k m
  exact ⟨l,(map_sub P z (m • g)).trans (((congrArg₂ (·-·) eq (map_nsmul P m g))).trans hl)⟩
end
end MasseyResearch



open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 4800000
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B⊆U)
    (e : placeEmbeddings K) {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : GalS K U →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (D : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
variable [Fintype (ramifiedAndInfinite U)]
variable (A : Finset (Places K)) (sub : (A:Set _)⊆U) (a : globalChars p K B)
    (detect : detectionKernel (charLoc (fun v => e (.inl v)) B) A=Submodule.span (ZMod p) {a})
    (adj : ∀ g, χ ⟨0,by omega⟩ g=a.val (transition K h g))
    (old : ∀ g∈(transition K h).ker, ∀ v : BlockSpace D (prefixM n hn), g • v=v)
    (hasse : ∀ x : shaTwo (selectedLoc e U) (InternalHom (GalS K U) (ZMod p) (ZMod p)), x.val=0)
theorem obtainObstruction {V H : Type} [AddCommGroup V] [AddCommGroup H]
    (π : V →+ H) (sur : Function.Surjective π) (c : V) (γ : H) (eq : γ = π c)
    (L N : H → Prop) (norm : V → Prop) (visible : H → Prop)
    (shift : ∀ (x : H) (m : ℕ), L x → L (x - m • γ))
    (see : ∀ x, ¬ N x → visible x)
    (normal : ∀ z, L (π z) → ∃ m : ℕ, norm (z - m • c))
    (bad : ¬ ∀ x, L x → ∃ m : ℕ, N (x - m • γ)) :
    ∃ f, norm f ∧ L (π f) ∧ visible (π f) := by
  obtain ⟨x,hx⟩ := Classical.not_forall.mp bad
  obtain ⟨hx,hn⟩ := _root_.not_imp.mp hx
  obtain ⟨z,rfl⟩ := sur x
  obtain ⟨m,hm⟩ := normal z hx
  refine ⟨_,hm,?_⟩
  rw [map_sub,map_nsmul,← eq]
  exact ⟨shift _ m hx,see _ (fun t => hn ⟨m,t⟩)⟩

include sub detect adj old in
theorem obstructingPrefixClass (bad : ¬reducePrefix e D hn) :
    ∃ f : Z1 (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)),
      (∀ g, firstEvaluation D hn (f.val g)=0) ∧
      (∀ j, ∃ m : ℕ, localRestrictionOne (selectedLoc e U j) (H1pi _ _ f)=m • localRestrictionOne (selectedLoc e U j) (actualGamma D hn)) ∧
      ∃ j, localRestrictionOne (selectedLoc e U j) (H1pi _ _ f)≠0 := by
  refine obtainObstruction (H1pi (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)))
    QuotientAddGroup.mk_surjective (prefixCocycle D hn) (actualGamma D hn) (actualBoundary D hn)
    (fun x => ∀ j, ∃ m : ℕ, localRestrictionOne (selectedLoc e U j) x=m • localRestrictionOne (selectedLoc e U j) (actualGamma D hn))
    (fun x => x ∈ arithmeticShaOne U e) (fun f => ∀ g, firstEvaluation D hn (f.val g)=0)
    (fun x => ∃ j, localRestrictionOne (selectedLoc e U j) x≠0)
    ?_ ?_ (arithmeticNormalize h e D hn A sub a detect adj old) bad
  · intro x m line j
    obtain ⟨k,hk⟩ := line j
    exact shiftedLocalLine e D hn j x (actualGamma D hn) k m hk
  · intro x hx
    by_contra none
    apply hx
    apply AddSubgroup.mem_iInf.mpr
    intro j
    exact Classical.byContradiction (fun nz => none ⟨j,nz⟩)
end
end MasseyResearch




open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 4800000
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {U : Set (Places K)}
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : (GalS K U) →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → (GalS K U) → ZMod p} (D E : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
    {J : Type} {L : J → Type} [∀ j,Group (L j)] [∀ j,TopologicalSpace (L j)] [∀ j,IsTopologicalGroup (L j)]
    (r : ∀ j,L j →ₜ* (GalS K U))
def prefixClassRank (x : H1 (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p))) :=
  localizationRank _ (primeAnnihilatesRow D hn) r x
theorem boundaryVisibleAt (j : J) (nonzero : ∃ g, χ ⟨0,by omega⟩ (r j g)≠0) :
    localRestrictionOne (r j) (actualGamma D hn)≠0 := by
  intro zero
  obtain ⟨g,hg⟩ := nonzero
  obtain ⟨w,hw⟩ := (restrictedClassZero (r j) (prefixCocycle D hn)).mp
    ((congrArg (localRestrictionOne (r j)) (actualBoundary D hn).symm).trans zero)
  have eval := congrArg (fun z : InternalHom (GalS K U) (smallRow D hn) (ZMod p) => z.toAddMonoidHom (blockBasis D (quotientM n hn) (firstIndex17 hn).val)) (hw g)
  change ((prefixCocycle D hn).val _).toAddMonoidHom _=w.toAddMonoidHom ((r j g)⁻¹ • blockBasis D (quotientM n hn) (firstIndex17 hn).val)-_ at eval
  rw [boundaryFirstCoordinate,firstFixed,sub_self] at eval
  exact (neg_ne_zero.mpr hg) eval

variable (F : Z1 (GalS K U) (InternalHom (GalS K U) (rowSpace D) (ZMod p))) (f : Z1 (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)))
    (c : ZMod p) (he : E.entry=modifiedEntry D F c)
    (proj : ∀ g, (F.val g).toAddMonoidHom.comp (sequenceWQ D hn).incl=(f.val g).toAddMonoidHom)
include he proj in
theorem rankAfterRow :
    prefixClassRank E hn r (actualGamma E hn)=prefixClassRank D hn r (actualGamma D hn-c.val • H1pi _ _ f) := by
  let a := (inferInstance : DistribMulAction (GalS K U) (InternalHom (GalS K U) (smallRow E hn) (ZMod p)))
  let b := (inferInstance : DistribMulAction (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)))
  have acts : a=b := by
    apply actionExtAt
    funext g z
    apply InternalHom.ext;apply AddMonoidHom.ext;intro v
    change z.toAddMonoidHom ((blockMatrix E (quotientM n hn) g⁻¹).mulVec v)=z.toAddMonoidHom ((blockMatrix D (quotientM n hn) g⁻¹).mulVec v)
    exact congrArg (fun m : Matrix (quotientM n hn).indices (quotientM n hn).indices (ZMod p) => z.toAddMonoidHom (m.mulVec v))
      (sameQuotientBlock D E F c he _ (by simp [quotientM]) g⁻¹)
  let z := prefixCocycle D hn-c.val • f
  have point : (prefixCocycle E hn).val=z.val := by
    funext g;apply InternalHom.ext;apply AddMonoidHom.ext;intro v
    change _=((prefixCocycle D hn).val g).toAddMonoidHom v-c.val • (f.val g).toAddMonoidHom v
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,smul_eq_mul]
    exact actualGammaDifference D hn E F c he f proj g v
  have eq := @transportCocycleRank (GalS K U) inferInstance inferInstance inferInstance p inferInstance (InternalHom (GalS K U) (smallRow D hn) (ZMod p)) inferInstance inferInstance inferInstance (primeAnnihilatesRow D hn) J L inferInstance inferInstance inferInstance r a b (inferInstance : ContinuousSMul (GalS K U) (InternalHom (GalS K U) (smallRow E hn) (ZMod p))) (inferInstance : ContinuousSMul (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)))
    (prefixCocycle E hn) z acts point
  let π := H1pi (GalS K U) (InternalHom (GalS K U) (smallRow D hn) (ZMod p))
  have right : π z=actualGamma D hn-c.val • π f :=
    (map_sub π (prefixCocycle D hn) (c.val • f)).trans (congrArg₂ (·-·) (actualBoundary D hn).symm (map_nsmul π c.val f))
  have middle : prefixClassRank E hn r (H1pi _ _ (prefixCocycle E hn))=prefixClassRank D hn r (π z) := eq
  exact ((congrArg (prefixClassRank E hn r) (actualBoundary E hn)).trans middle).trans (congrArg (prefixClassRank D hn r) right)
end
end MasseyResearch



open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 4800000
variable {K : Type} [Field K] [NumberField K] {B U : Set (Places K)} (h : B⊆U)
    (e : placeEmbeddings K) {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : GalS K U →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (D : DefiningSystem (GalS K U) (ZMod p) n χ) (hn : 3≤n)
variable [Fintype (ramifiedAndInfinite U)]
variable (A : Finset (Places K)) (sub : (A:Set _)⊆U) (a : globalChars p K B)
    (detect : detectionKernel (charLoc (fun v => e (.inl v)) B) A=Submodule.span (ZMod p) {a})
    (adj : ∀ g, χ ⟨0,by omega⟩ g=a.val (transition K h g))
    (old : ∀ g∈(transition K h).ker, ∀ v : BlockSpace D (prefixM n hn), g • v=v)
    (hasse : ∀ x : shaTwo (selectedLoc e U) (InternalHom (GalS K U) (ZMod p) (ZMod p)), x.val=0)
theorem localizedDifference {H L : Type*} [AddCommGroup H] [AddCommGroup L] (P : H →+ L) (x y : H) (k : ℕ)
    (eq : P x=k • P y) : P (x-k • y)=0 :=
  (map_sub P _ _).trans (sub_eq_zero.mpr (eq.trans (map_nsmul P k y).symm))
include sub detect adj old hasse in
theorem decreaseArithmeticRank (q : ramifiedAndInfinite U) (visible : ∃ g, χ ⟨0,by omega⟩ (selectedLoc e U q g)≠0)
    [Finite (prefixH D hn)] (bad : ¬reducePrefix e D hn) :
    ∃ E : DefiningSystem (GalS K U) (ZMod p) n χ,
      (∀ g∈(transition K h).ker, ∀ v : BlockSpace E (prefixM n hn), g • v=v) ∧
      (∀ g, blockMatrix E (quotientN n) g=blockMatrix D (quotientN n) g) ∧
      prefixClassRank E hn (selectedLoc e U) (actualGamma E hn) < prefixClassRank D hn (selectedLoc e U) (actualGamma D hn) := by
  classical
  obtain ⟨f,normal,fline,j,hj⟩ := obstructingPrefixClass h e D hn A sub a detect adj old bad
  let r := selectedLoc e U j
  obtain ⟨k,hk⟩ := fline j
  have inv := localMultipleInverse (p:=p) (localRestrictionOne r (actualGamma D hn))
    (fun i => powerLocalRow D hn r i (actualGamma D hn)) k (fun eq => hj (hk.trans eq))
  let c := (k:ZMod p)⁻¹
  obtain ⟨E,F,he,proj,Q,_,same⟩ := arithmeticFirstRow h e D hn old f fline hasse normal c
  let γ := actualGamma D hn
  let y := H1pi _ _ f
  have kill : localRestrictionOne r (γ-c.val • y)=0 := by
    letI := restrictAction (InternalHom (GalS K U) (smallRow D hn) (ZMod p)) r
    letI : ContinuousSMul (AbsoluteGaloisGroup (placeField K j.val)) (InternalHom (GalS K U) (smallRow D hn) (ZMod p)) := ⟨(continuous_smul (M:=GalS K U) (X:=InternalHom (GalS K U) (smallRow D hn) (ZMod p))).comp (((selectedLoc e U j).continuous.comp continuous_fst).prodMk continuous_snd)⟩
    refine localizedDifference (H:=prefixH D hn) (L:=H1 (AbsoluteGaloisGroup (placeField K j.val)) (InternalHom (GalS K U) (smallRow D hn) (ZMod p))) (localRestrictionOne (M:=InternalHom (GalS K U) (smallRow D hn) (ZMod p)) (selectedLoc e U j)) (actualGamma D hn) (H1pi _ _ f) c.val ?_
    exact inv.trans (congrArg (fun v => c.val • v) hk.symm)
  let φ := selectedLoc e U q
  have oldq := boundaryVisibleAt D hn (selectedLoc e U) q visible
  have newq : localRestrictionOne φ (γ-c.val • y)≠0 := by
    intro zero
    have e0 := boundaryVisibleAt E hn (selectedLoc e U) q visible
    apply e0
    apply rowLocalUpdate D E hn F f c he proj φ
    exact (congrArg (fun z : prefixH D hn => localRestrictionOne φ (z-c.val • y)) (actualBoundary D hn).symm).trans zero
  have drop := localClassRankDrop (InternalHom (GalS K U) (smallRow D hn) (ZMod p)) (primeAnnihilatesRow D hn)
    (selectedLoc e U) γ y c.val fline j hj kill q oldq newq
  refine ⟨E,fun g hg v => ?_,Q,(rankAfterRow D E hn (selectedLoc e U) F f c he proj).trans_lt drop⟩
  change (blockMatrix E (prefixM n hn) g).mulVec v=v
  rw [same g hg];exact old g hg v
end
end MasseyResearch



open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
set_option maxHeartbeats 4800000
variable {K : Type} [Field K] [NumberField K] {B : Set (Places K)} (U : Finset (Places K)) (h : B⊆(↑U : Set (Places K)))
    (e : placeEmbeddings K) {p : ℕ} [Fact p.Prime]
local instance : DistribMulAction (GalS K U) (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : GalS K U →* AddMonoid.End (ZMod p))
local instance : ContinuousSMul (GalS K U) (ZMod p) := ⟨continuous_snd⟩
variable {n : ℕ} {χ : Fin n → GalS K U → ZMod p} (hn : 3≤n) [Fintype (ramifiedAndInfinite (K:=K) (↑U : Set (Places K)))]
    (A : Finset (Places K)) (sub : (↑A : Set (Places K)) ⊆ (↑U : Set (Places K))) (a : globalChars p K B)
    (detect : detectionKernel (charLoc (fun v => e (.inl v)) B) A=Submodule.span (ZMod p) {a})
    (adj : ∀ g, χ ⟨0,by omega⟩ g=a.val (transition K h g))
    (hasse : ∀ x : shaTwo (selectedLoc e U) (InternalHom (GalS K U) (ZMod p) (ZMod p)), x.val=0)
    (q : Places K) (hq : q∈U) (visible : charLoc (fun v => e (.inl v)) B q a≠0)
include adj hq visible in
theorem selectedFirstVisible :
    ∃ g, χ ⟨0,by omega⟩ (selectedLoc e (↑U) (⟨Sum.inl q,hq⟩ : ramifiedAndInfinite (K:=K) (↑U : Set (Places K))) g)≠0 := by
  by_contra none
  apply visible
  apply Subtype.ext;funext g
  have ne := Classical.byContradiction (p:=χ ⟨0,by omega⟩ (localToGaloisGroupS K (↑U) q (e (.inl q)) g)=0)
    (fun nz => none ⟨g,nz⟩)
  exact (congrArg a.val (transitionLocal K h q (e (.inl q)) g).symm).trans ((adj _).symm.trans ne)

variable [Finite (globalChars p K U)]
include sub detect adj hasse hq visible in
theorem terminateByObstructionRank (D : DefiningSystem (GalS K U) (ZMod p) n χ)
    (old : ∀ g∈(transition K h).ker, ∀ v : BlockSpace D (prefixM n hn), g • v=v) :
    ∃ E : DefiningSystem (GalS K U) (ZMod p) n χ,
      (∀ g∈(transition K h).ker, ∀ v : BlockSpace E (prefixM n hn), g • v=v) ∧
      (∀ g, blockMatrix E (quotientN n) g=blockMatrix D (quotientN n) g) ∧ reducePrefix e E hn := by
  classical
  by_cases ok : reducePrefix e D hn
  · exact ⟨D,old,fun _ => rfl,ok⟩
  haveI : Finite (prefixH D hn) := finiteRowHOne D (quotientM n hn) (fun _ _ => rfl)
  obtain ⟨N,hN,fix,lt⟩ := decreaseArithmeticRank h e D hn A sub a detect adj old hasse ⟨Sum.inl q,hq⟩
    (selectedFirstVisible U h e hn a adj q hq visible) ok
  obtain ⟨E,he,eq,red⟩ := terminateByObstructionRank N hN
  exact ⟨E,he,fun g => (eq g).trans (fix g),red⟩
termination_by prefixClassRank D hn (selectedLoc e (↑U)) (actualGamma D hn)

/- Proposition 8.8. The preimage of every locally trivial class is constructed at a
new defining system for the same tuple. -/
include sub detect adj hasse hq visible in
theorem preparedPrefixByRank (D : DefiningSystem (GalS K U) (ZMod p) n χ)
    (old : ∀ g∈(transition K h).ker, ∀ v : BlockSpace D (prefixM n hn), g • v=v) :
    ∃ E : DefiningSystem (GalS K U) (ZMod p) n χ,
      (∀ g∈(transition K h).ker, ∀ v : BlockSpace E (prefixM n hn), g • v=v) ∧
      (∀ g, blockMatrix E (quotientN n) g=blockMatrix D (quotientN n) g) ∧
      Function.Surjective (pushShaOne (selectedLoc e U) (projectedDual (ZMod p) (sequenceZM E hn))) := by
  obtain ⟨E,good,eq,red⟩ := terminateByObstructionRank U h e hn A sub a detect adj hasse q hq visible D old
  refine ⟨E,good,eq,selectedRowOnto h e A sub q hq a detect visible (sequenceZM E hn)
    (coordFirst17 E hn) (coordFirst17Split E hn) (actualRow E hn) (actualRowAction E hn) ?_⟩
  unfold reducePrefix at red
  rw [actualBoundary] at red
  exact red
end
end MasseyResearch


open TauCeti TauCeti.ContCohomology GroundTheory.Global NumberField MasseyResearch
namespace PhaseSeventeen
attribute [local instance] PhaseSixteen.scalarAct PhaseSixteen.scalarCont
variable {K : FiniteSubfield} {p : ℕ} [Fact p.Prime] [DecidableEq (Places K.1)]
theorem buildSelectedPreparation (e : placeEmbeddings K.1) (par : Odd p ∨ IsTotallyComplex K.1)
    (roots : hasRoots K.1 p) (B : Finset (Places K.1)) (above : primesOverP K.1 p ⊆ B)
    (S : Set (Places K.1)) (a : globalChars p K.1 B) (U : Finset (Places K.1))
    (h : (B : Set _) ⊆ (↑U : Set (Places K.1))) (selected :
      ∃ (A : Finset (Places K.1)) (q : Places K.1) (T : Finset (Places K.1)), U=insert q (B∪A)∪T ∧
        ↑A ⊆ {v | v∈S ∧ v∉B} ∧ q∈S ∧ q∉B∪A ∧ detectionKernel (charLoc (fun v => e (.inl v)) B) A=Submodule.span (ZMod p) {a} ∧
        charLoc (fun v => e (.inl v)) B q a≠0 ∧ ↑T ⊆ {v | v∈S ∧ v∉insert q (B∪A) ∧ charLoc (fun v => e (.inl v)) B v a≠0} ∧
        detectionKernel (charLoc (p:=p) (fun v => e (.inl v)) (insert q (B∪A) : Finset _)) T=⊥ )
    (n : ℕ) (hn : 3 ≤ n) (xs : Fin n → globalChars p K.1 B) (first : xs ⟨0,by omega⟩ = a) :
    stagesWork B U xs := by
  classical
  have dual := PhaseSixteen.classicalAt e par roots
  refine ⟨h,fun defn => ?_⟩
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨A,q,T,rfl,inside,hq,fresh,detect,vis,visible,detT⟩ := selected
  let X := insert q (B∪A)
  let V := X∪T
  have bx : B⊆X := fun v hv => Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)
  have ax : A⊆X := fun v hv => Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)
  have xv : X⊆V := Finset.subset_union_left
  have subA : (↑A : Set (Places K.1)) ⊆ (↑V : Set (Places K.1)) := Finset.coe_subset.mpr (ax.trans xv)
  have qV : q∈V := xv (Finset.mem_insert_self _ _)
  let e0 := fun v : Places K.1 => e (.inl v)
  let ys (i : Fin n) := pullChar (transition K.1 h) (xs i)
  obtain ⟨D⟩ := defn
  let D0 := restrictSystem xs D (transition K.1 h)
  letI : Finite (ramifiedAndInfinite (K:=K.1) (↑V : Set (Places K.1))) := finiteSelectedPlaces V
  letI : Fintype (ramifiedAndInfinite (K:=K.1) (↑V : Set (Places K.1))) := Fintype.ofFinite _
  obtain ⟨P0,Pr⟩ := dual.2.2 V (above.trans (bx.trans xv))
  haveI : Finite (globalChars p K.1 V) := PhaseSixteen.finiteAt V (above.trans (bx.trans xv))
  have H0 := scalarDualHasse e (↑V) P0 (arithmeticScalarShaZero h e A subA q qV a detect vis
    (AddMonoidHom.id (ZMod p)) Function.injective_id (fun _ _ => rfl))
  have first' (g : GalS K.1 V) : (ys ⟨0,by omega⟩).val g=a.val (transition K.1 h g) :=
    congrArg (fun z : globalChars p K.1 B => z.val (transition K.1 h g)) first
  obtain ⟨E,_,_,onto⟩ := preparedPrefixByRank V h e hn A subA a detect first' H0 q qV vis D0 (initialPrefixInflates (transition K.1 h) hn xs D)
  have disj : Disjoint X T := Finset.disjoint_left.mpr (fun ⦃v⦄ hx ht => (visible ht).2.1 hx)
  have approx := approximationAtDetection e X T (dual.2.1 X T (above.trans bx) disj) detT
  have see (v) (ht : v∈T) : pullChar (restrictedLoc K.1 e (↑V) (.inl v)) (ys ⟨0,by omega⟩)≠0 := by
    have ne := (visible ht).2.2
    intro z;apply ne
    have at0 := (charLocInflate e0 h (xs ⟨0,by omega⟩) v).symm.trans z
    exact (congrArg (charLoc e0 (↑B) v) first).symm.trans at0
  obtain ⟨t,good⟩ := allPlaceCorrection e X T hn ys E dual.1 see approx
  exact PhaseSixteen.preparedAt e par roots V (above.trans (bx.trans xv)) hn E onto t good
end PhaseSeventeen
#check @MasseyResearch.finiteRowHOne
#print axioms MasseyResearch.finiteRowHOne
#check @MasseyResearch.arithmeticFirstRow
#print axioms MasseyResearch.arithmeticFirstRow
#check @MasseyResearch.arithmeticNormalize
#print axioms MasseyResearch.arithmeticNormalize
#check @MasseyResearch.inSupport
#print axioms MasseyResearch.inSupport
#check @MasseyResearch.shiftedLocalLine
#print axioms MasseyResearch.shiftedLocalLine
#check @MasseyResearch.obstructingPrefixClass
#print axioms MasseyResearch.obstructingPrefixClass
#check @MasseyResearch.boundaryVisibleAt
#print axioms MasseyResearch.boundaryVisibleAt
#check @MasseyResearch.rankAfterRow
#print axioms MasseyResearch.rankAfterRow
#check @MasseyResearch.decreaseArithmeticRank
#print axioms MasseyResearch.decreaseArithmeticRank
#check @MasseyResearch.selectedFirstVisible
#print axioms MasseyResearch.selectedFirstVisible
#check @MasseyResearch.terminateByObstructionRank
#print axioms MasseyResearch.terminateByObstructionRank
#check @MasseyResearch.preparedPrefixByRank
#print axioms MasseyResearch.preparedPrefixByRank
#check @PhaseSeventeen.buildSelectedPreparation
#print axioms PhaseSeventeen.buildSelectedPreparation
#check @MasseyResearch.localizedDifference
#print axioms MasseyResearch.localizedDifference
#check @MasseyResearch.obtainObstruction
#print axioms MasseyResearch.obtainObstruction
