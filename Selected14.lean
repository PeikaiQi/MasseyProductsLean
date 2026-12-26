import Change14
open GroundTheory.Global GroundTheory.ProfCoh TauCeti TauCeti.RestrictedRamification
open MasseyResearch NumberField IsDedekindDomain
namespace PhaseFourteen
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime]

def asMap {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (f : G ≃ₜ* H) : G →ₜ* H := ⟨f.toMulEquiv.toMonoidHom, f.continuous_toFun⟩

def changeChars {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (f : G ≃ₜ* H) : scalarChars p G ≃ₗ[ZMod p] scalarChars p H where
  toLinearMap := pullChar (asMap f.symm)
  invFun := pullChar (asMap f)
  left_inv x := by
    apply Subtype.ext
    funext g
    exact congrArg x.val (f.symm_apply_apply g)
  right_inv x := by
    apply Subtype.ext
    funext g
    exact congrArg x.val (f.apply_symm_apply g)

theorem squareEval {X X' Y Y' : Type} [Group X] [Group X'] [Group Y] [Group Y']
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (a : X ≃ₜ* X') (b : Y ≃ₜ* Y') (r : Y →ₜ* X) (s : Y' →ₜ* X')
    (sq : ∀ y, a (r y) = s (b y)) (x : scalarChars p X') :
    pullChar s x = changeChars b (pullChar r (pullChar (asMap a) x)) := by
  apply Subtype.ext
  funext g
  apply congrArg x.val
  change s g = a (r (b.symm g))
  rw [sq,b.apply_symm_apply]

theorem familyApply {F Y : Type} [Field F] [NumberField F] [Field Y] [Algebra F Y] [IsGalois F Y]
    (S : Set (Places F)) (i : ∀ v : S, Y →ₐ[F] AlgebraicClosure (v.val.adicCompletion F))
    (v : S) (σ : Gal(AlgebraicClosure (v.val.adicCompletion F)/v.val.adicCompletion F)) :
    gsFinFamily S i v σ = decompHomS (v.val.adicCompletion F) S (i v) σ := rfl

theorem exactFamily {F Y : Type} [Field F] [NumberField F] [Field Y] [Algebra F Y] [IsGalois F Y]
    (S : Set (Places F)) (c : SeparableClosure F ≃ₐ[F] Y)
    (t : ∀ v : S, SeparableClosure F →ₐ[F] SeparableClosure (v.val.adicCompletion F))
    (d : ∀ v : S, SeparableClosure (v.val.adicCompletion F) ≃ₐ[v.val.adicCompletion F]
      AlgebraicClosure (v.val.adicCompletion F))
    (v : S) (σ : AbsoluteGaloisGroup (v.val.adicCompletion F)) :
    autChange (stageIso S c) (localToGaloisGroupS F S v.val (t v) σ) =
      gsFinFamily S (fun w => (((d w).restrictScalars F).toAlgHom.comp (t w)).comp c.symm.toAlgHom)
        v (autChange (d v) σ) :=
  (chosenSquare S c v.val (t v) (d v) σ).trans
    (familyApply S (fun w => (((d w).restrictScalars F).toAlgHom.comp (t w)).comp c.symm.toAlgHom)
      v (autChange (d v) σ)).symm

variable {K : FiniteSubfield} (e : placeEmbeddings K.1) (V : Finset (Places K.1))
local notation "Ω" => AlgebraicClosure ℚ
set_option quotPrecheck false
local notation "G" => galUnramifiedOutside K.1 Ω (↑V)
local notation "C" => IsAlgClosure.equiv K.1 (SeparableClosure K.1) Ω

def localCongr (v : Places K.1) :=
  IsAlgClosure.equiv (v.adicCompletion K.1) (SeparableClosure (v.adicCompletion K.1))
    (AlgebraicClosure (v.adicCompletion K.1))

def finiteChoice (v : Places K.1) :
    Ω →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1) :=
  (((localCongr (K:=K) v).restrictScalars K.1).toAlgHom.comp (e (.inl v))).comp (C).symm.toAlgHom

local notation "φ" => gsFinFamily (↑V) (fun v => finiteChoice e v.val)
local notation "gc" => autChange (stageIso (↑V : Set (Places K.1)) C)
local notation "lc" => fun v : ↥V => autChange (localCongr (K:=K) v.val)

theorem charSquare (v : ↥V) (x : scalarChars p G) :
    pullChar ((φ) v) x = changeChars ((lc) v)
      (charLoc (fun q => e (.inl q)) (↑V) v.val (pullChar (asMap (gc)) x)) := by
  refine squareEval (gc) ((lc) v) (localToGaloisGroupS K.1 (↑V) v.val (e (.inl v.val))) ((φ) v) ?_ x
  intro σ
  exact exactFamily (F:=K.1) (Y:=Ω) (↑V) C (fun w => e (.inl w.val))
    (fun w => localCongr (K:=K) w.val) v σ

theorem selectedCharacters (cover : ∀ v : Places K.1, (p : 𝓞 K.1) ∈ v.asIdeal → v ∈ V)
    (parity : Odd p ∨ IsTotallyComplex K.1) (h : hasRoots K.1 p) :
    ∃ P : (v : ↥V) → newLocalChars (p:=p) v.val ≃ₗ[ZMod p] Module.Dual (ZMod p) (newLocalChars (p:=p) v.val),
      ∀ x : ∀ v : ↥V, newLocalChars (p:=p) v.val,
        (∀ y : globalChars p K.1 (↑V), ∑ v, P v (x v)
          (charLoc (fun q => e (.inl q)) (↑V) v.val y) = 0) →
          ∃ z : globalChars p K.1 (↑V), ∀ v : ↥V,
            charLoc (fun q => e (.inl q)) (↑V) v.val z = x v := by
  let a (v : ↥V) := changeChars (p:=p) ((lc) v)
  have ar := ordinaryCharacters (K:=K) (↑V) (fun v => finiteChoice e v.val) cover parity h
  let Q := ar.choose
  refine ⟨fun v => ((a v).trans (Q v)).trans (a v).dualMap,?_⟩
  intro x ann
  have lift := ar.choose_spec (fun v => a v (x v)) (fun y => by
    refine Eq.trans ?_ (ann (pullChar (asMap (gc)) y))
    apply Finset.sum_congr rfl
    intro v _
    exact congrArg (Q v (a v (x v))) (charSquare e V v y))
  exact ⟨pullChar (asMap (gc)) lift.choose,fun v =>
    (a v).injective ((charSquare e V v lift.choose).symm.trans (lift.choose_spec v))⟩
end
end PhaseFourteen
#check @PhaseFourteen.asMap
#print axioms PhaseFourteen.asMap
#check @PhaseFourteen.changeChars
#print axioms PhaseFourteen.changeChars
#check @PhaseFourteen.localCongr
#print axioms PhaseFourteen.localCongr
#check @PhaseFourteen.finiteChoice
#print axioms PhaseFourteen.finiteChoice
#check @PhaseFourteen.charSquare
#print axioms PhaseFourteen.charSquare
#check @PhaseFourteen.selectedCharacters
#print axioms PhaseFourteen.selectedCharacters
#check @PhaseFourteen.squareEval
#print axioms PhaseFourteen.squareEval
#check @PhaseFourteen.familyApply
#print axioms PhaseFourteen.familyApply
#check @PhaseFourteen.exactFamily
#print axioms PhaseFourteen.exactFamily
