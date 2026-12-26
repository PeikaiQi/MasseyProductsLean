import Tower17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.Global TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch NumberField PhaseFourteen PhaseSixteen IsDedekindDomain
namespace PhaseSeventeen
noncomputable section
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  (e : K ≃+* L) {p : ℕ} [Fact p.Prime]
  {A : Set (Places K)} {B : Set (Places L)}
  (h : ∀ v, changePlaces e v ∈ B ↔ v ∈ A)
  (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
  (σ : ∀ v : Places L, SeparableClosure L →ₐ[L] SeparableClosure (v.adicCompletion L))

theorem locTransport (v : Places K) (x : globalChars p L B) :
    charLoc σ B (changePlaces e v) x = 0 ↔
    charLoc τ A v ((changeChars (across e h)).symm x) = 0 := by
  let w := changePlaces e v
  let c := closureChange e
  have sq (a) : c (algebraMap K _ a)=algebraMap L _ (e a) := IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _
  let j := atPlace e c sq v (τ v)
  let b := absChange (changeCompletion e v)
  have point (g) : (charLoc σ B w x).val (b g) = (charLoc τ A v ((changeChars (across e h)).symm x)).val g := by
    have eq : across e h (localToGaloisGroupS K A v (τ v) g) = localToGaloisGroupS L B w j (b g) :=
      (acrossSpec e h (absoluteGaloisGroupMap (τ v) g)).trans
        (congrArg (restrictionS L (SeparableClosure L) B) (localSquare e c sq v (τ v) g))
    exact (show x.val (localToGaloisGroupS L B w (σ w) (b g)) = x.val (localToGaloisGroupS L B w j (b g)) from
      scalarLocEmbeddingIndependent B w j (σ w) x (b g)).trans (congrArg x.val eq.symm)
  constructor
  · intro hz
    apply Subtype.ext;funext g
    exact (point g).symm.trans (congrArg (fun a : newLocalChars (p:=p) w => a.val (b g)) hz)
  · intro hz
    apply Subtype.ext;funext g
    obtain ⟨y,rfl⟩ := b.surjective g
    exact (point y).trans (congrArg (fun a : newLocalChars (p:=p) v => a.val y) hz)

def backSet (e : K ≃+* L) (V : Finset (Places L)) : Finset (Places K) :=
  V.map (changePlaces e).symm.toEmbedding

theorem backMem (V : Finset (Places L)) (v : Places K) :
    changePlaces e v ∈ V ↔ v ∈ backSet e V := by
  simp only [backSet,Finset.mem_map,Equiv.toEmbedding_apply,Equiv.symm_apply_eq]
  simp

theorem forwardMem (U : Finset (Places K)) (v : Places K) :
    changePlaces e v ∈ U.map (changePlaces e).toEmbedding ↔ v ∈ U := by simp

include h in
theorem transferRank (rank : rankTwoConditions (p:=p) τ A) : rankTwoConditions (p:=p) σ B := by
  intro V above inside
  let U := backSet e V
  have hv (v) : changePlaces e v ∈ (↑V : Set _) ↔ v ∈ (↑U : Set _) := backMem e V v
  have hp : primesOverP K p ⊆ U := by
    intro v h₀
    exact (hv v).mp (above ((mem_primesOverP L p _).mpr ((coverChange e v p).mpr ((mem_primesOverP K p _).mp h₀))))
  obtain ⟨d1,d2⟩ := rank U hp (fun v z => (h v).mp (inside ((hv v).mpr z)))
  let f := (changeChars (p:=p) (across e hv)).symm
  have eq (v) (x : globalChars p L V) := locTransport e hv τ σ v x
  constructor
  · apply (dOneLocalization σ B V).mpr
    intro a b ha hb
    have dc := (dOneLocalization τ A U).mp d1 (f a) (f b) (map_ne_zero_iff f f.injective |>.mpr ha)
      (map_ne_zero_iff f f.injective |>.mpr hb)
    apply (dc.image (changePlaces e).injective.injOn).mono
    rintro _ ⟨v,⟨s,t,x,y⟩,rfl⟩
    exact ⟨(h v).mpr s,mt (hv v).mp t,mt (eq v a).mp x,mt (eq v b).mp y⟩
  · apply (dTwoLocalization σ B V).mpr
    intro a x ha hx
    have ne : f x ∉ Submodule.span (ZMod p) {f a} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨s,hs⟩
      exact hx (Submodule.mem_span_singleton.mpr ⟨s,f.injective ((map_smul f s a).trans hs)⟩)
    have dc := (dTwoLocalization τ A U).mp d2 (f a) (f x) ((map_ne_zero_iff f f.injective).mpr ha) ne
    apply (dc.image (changePlaces e).injective.injOn).mono
    rintro _ ⟨v,⟨s,t,y,z⟩,rfl⟩
    exact ⟨(h v).mpr s,mt (hv v).mp t,(eq v a).mpr y,mt (eq v x).mp z⟩

theorem stageTransport {X : Finset (Places K)} {Y V : Finset (Places L)}
    (xy : ∀ v, changePlaces e v ∈ (↑Y : Set _) ↔ v ∈ (↑X : Set _))
    {n : ℕ} (hn : 3 ≤ n) (xs : Fin n → globalChars p K X)
    (ok : stagesWork Y V (fun j => changeChars (across e xy) (xs j))) :
    stagesWork X (backSet e V) xs := by
  obtain ⟨inc,good⟩ := ok
  let h : (↑X : Set (Places K)) ⊆ (↑(backSet e V) : Set _) :=
    fun v hx => (backMem e V v).mp (inc ((xy v).mpr hx))
  refine ⟨h,fun ⟨D⟩ => ?_⟩
  let u := across e xy
  let t (v) : changePlaces e v ∈ (↑V : Set _) ↔ v ∈ (↑(backSet e V) : Set _) := backMem e V v
  let w := across e t
  have sq (g) : transition L inc (w g) = u (transition K h g) := by
    obtain ⟨g,rfl⟩ := (restrictionQuotient K (↑(backSet e V))).surjective g
    dsimp only [w,u]
    rw [acrossSpec,transitionSpec,transitionSpec,acrossSpec]
  haveI : NeZero n := ⟨by omega⟩
  have ok' := good ⟨restrictSystem xs D (asMap u.symm)⟩
  let ys := fun j => pullChar (transition L inc) (changeChars u (xs j))
  have lift := pullZero17 (by omega) ys (asMap w) ok'
  have eq : (fun i g => (ys i).val (asMap w g)) = (fun i g => (xs i).val (transition K h g)) := by
    funext i g
    change (xs i).val (u.symm (transition L inc (w g))) = _
    rw [sq,u.symm_apply_apply]
  rw [eq] at lift
  exact lift
end
end PhaseSeventeen
#check @PhaseSeventeen.locTransport
#print axioms PhaseSeventeen.locTransport
#check @PhaseSeventeen.backMem
#print axioms PhaseSeventeen.backMem
#check @PhaseSeventeen.transferRank
#print axioms PhaseSeventeen.transferRank
#check @PhaseSeventeen.stageTransport
#print axioms PhaseSeventeen.stageTransport
