import Full17
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option linter.all false
set_option quotPrecheck false

open GroundTheory.Global TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology MasseyResearch NumberField PhaseSixteen IsDedekindDomain
namespace PhaseSeventeen
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {S : Set (Places K)}

theorem finiteSubstage (P : Finset (Places K)) (hP : ↑P ⊆ S)
    (x : maxUnramifiedOutside K (SeparableClosure K) S) :
    ∃ B : Finset (Places K), P ⊆ B ∧ ↑B ⊆ S ∧
      x.val ∈ maxUnramifiedOutside K (SeparableClosure K) (↑B) := by
  classical
  obtain ⟨E,hf,hu,hx⟩ := (GroundTheory.ProfCoh.mem_maxUnramifiedOutside_iff S).mp x.property
  haveI : NumberField E := NumberField.of_module_finite K _
  let f := (finite_setOf_exists_ramificationIdx_ne_one K E).inter_of_right S
  let B := P ∪ f.toFinset
  refine ⟨B,Finset.subset_union_left,?_,?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact hP h
    · exact (f.mem_toFinset.mp h).1
  refine (GroundTheory.ProfCoh.mem_maxUnramifiedOutside_iff (↑B : Set (Places K))).mpr ⟨E,hf,?_,hx⟩
  intro v hv
  by_cases vs : v∈S
  · intro Q hQ hOver
    apply Algebra.isUnramifiedAt_iff_of_isDedekindDomain.mpr
    by_contra ne
    let w : HeightOneSpectrum (𝓞 E) := ⟨Q,hQ,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
    exact hv (Finset.mem_union_right _ (f.mem_toFinset.mpr ⟨vs,w,hOver,ne⟩))
  · exact hu v vs

theorem jointlyFaithful (P : Finset (Places K)) (hP : ↑P ⊆ S)
    (a b : GalS K S)
    (eq : ∀ (B : Finset (Places K)), P ⊆ B → ∀ h : (↑B : Set (Places K)) ⊆ S, transition K h a = transition K h b) :
    a = b := by
  obtain ⟨g,rfl⟩ := (restrictionQuotient K S).surjective a
  obtain ⟨t,rfl⟩ := (restrictionQuotient K S).surjective b
  apply AlgEquiv.ext;intro x;apply Subtype.ext
  obtain ⟨B,inc,h,hx⟩ := finiteSubstage P hP x
  let y : maxUnramifiedOutside K (SeparableClosure K) (↑B) := ⟨x.val,hx⟩
  have q := eq B inc h
  rw [transitionSpec,transitionSpec] at q
  exact (AlgEquiv.restrictNormal_commutes g _ x).trans ((AlgEquiv.restrictNormal_commutes g _ y).symm.trans
    ((congrArg (fun r : GalS K B => (r y).val) q).trans
      ((AlgEquiv.restrictNormal_commutes t _ y).trans (AlgEquiv.restrictNormal_commutes t _ x).symm)))

theorem finiteFactor (P : Finset (Places K)) (hP : ↑P ⊆ S)
    {X : Type} [TopologicalSpace X] [DiscreteTopology X] (f : GalS K S → X) (cf : Continuous f) :
    ∃ B : Finset (Places K), P ⊆ B ∧ ∃ h : (↑B : Set (Places K)) ⊆ S,
      ∀ a b, transition K h a = transition K h b → f a = f b := by
  classical
  let I := {B : Finset (Places K) // P ⊆ B ∧ (↑B : Set (Places K)) ⊆ S}
  let R (i : I) : Set (GalS K S × GalS K S) := {x | transition K i.property.2 x.1 = transition K i.property.2 x.2}
  have cl (i : I) : IsClosed (R i) :=
    isClosed_eq ((transition K i.property.2).continuous.comp continuous_fst)
      ((transition K i.property.2).continuous.comp continuous_snd)
  let D : Set (GalS K S × GalS K S) := {x | f x.1 ≠ f x.2}
  have compact : IsCompact D := by
    have closed : IsClosed D := (isClosed_discrete {x : X × X | x.1 ≠ x.2}).preimage
      ((cf.comp continuous_fst).prodMk (cf.comp continuous_snd))
    exact closed.isCompact
  by_contra none
  suffices any : ∀ J : Finset I, (D ∩ ⋂ i ∈ J, R i).Nonempty by
    obtain ⟨⟨a,b⟩,ne,mem⟩ := compact.inter_iInter_nonempty R cl any
    exact ne (congrArg f (jointlyFaithful P hP a b (fun B inc h => Set.mem_iInter.mp mem ⟨B,inc,h⟩)))
  intro J
  let B := P ∪ J.biUnion (fun i => i.val)
  have h : (↑B : Set (Places K)) ⊆ S := by
    intro v hv
    rcases Finset.mem_union.mp hv with u|u
    · exact hP u
    obtain ⟨i,_,t⟩ := Finset.mem_biUnion.mp u
    exact i.property.2 t
  have no : ¬ ∀ a b, transition K h a = transition K h b → f a = f b :=
    fun ok => none ⟨B,Finset.subset_union_left,h,ok⟩
  push Not at no
  obtain ⟨a,b,eq,ne⟩ := no
  refine ⟨(a,b),ne,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
  have t : (↑i.val : Set (Places K)) ⊆ (↑B : Set (Places K)) :=
    fun v hv => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)
  exact (tower17 t h a).trans ((congrArg (transition K t) eq).trans (tower17 t h b).symm)

variable {n : ℕ}
theorem descendSystemAlong {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (q : G →ₜ* H) (quotient : Topology.IsQuotientMap q) (hn : 3≤n) [NeZero n]
    {χ : Fin n → G → ZMod p} (D : DefiningSystem G (ZMod p) n χ)
    (eq : ∀ g t, q g = q t → (fun i j => D.entry i j g) = (fun i j => D.entry i j t)) :
    ∃ x : Fin n → H → ZMod p, MasseyDefined x ∧ ∀ i, x i ∘ q = χ i := by
  classical
  let s := Function.surjInv quotient.surjective
  have qs : Function.RightInverse s q := Function.rightInverse_surjInv _
  let f i j := D.entry i j ∘ s
  have back i j g : f i j (q g)=D.entry i j g := congrFun (congrFun (eq _ _ (qs (q g))) i) j
  let x (i : Fin n) := f i.castSucc i.succ
  refine ⟨x,⟨⟨f,?_,fun _ => rfl,?_,?_⟩⟩,?_⟩
  · intro i j;apply quotient.continuous_iff.mpr
    rw [show f i j ∘ q = D.entry i j from funext (back i j)];exact D.continuous_entry i j
  · intro i j hij hc g t
    obtain ⟨a,rfl⟩ := quotient.surjective g
    obtain ⟨b,rfl⟩ := quotient.surjective t
    change f i j (q a*q b)=f i j (q a)+f i j (q b)+∑ m ∈ Finset.Ioo i j, f i m (q a)*f m j (q b)
    simp only [← map_mul,back,D.entry_mul i j hij hc]
  · intro i j bad;funext b;change D.entry i j (s b)=0;rw [D.entry_eq_zero i j bad];rfl
  · intro i;funext g;exact (back i.castSucc i.succ g).trans (congrFun (D.entry_castSucc_succ i) g)


theorem partTwoFromQuantitative [DecidableEq (Places K)]
    (τ : ∀ v : Places K, SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (quant : quantitativeStatement (p:=p) τ S) (roots : hasRoots K p) (base : ↑(primesOverP K p) ⊆ S)
    (rank : rankTwoConditions (p:=p) τ S) :
    ∀ n, 3≤n → ∀ χ : Fin n → GalS K S → ZMod p, MasseyDefined χ → MasseyContainsZero χ := by
  intro n hn χ defn
  obtain ⟨D⟩ := defn
  haveI : NeZero n := ⟨by omega⟩
  let f := fun g i j => D.entry i j g
  have cf : Continuous f := continuous_pi fun i => continuous_pi fun j => D.continuous_entry i j
  obtain ⟨B,above,sub,eq⟩ := finiteFactor (primesOverP K p) base f cf
  obtain ⟨x,dx,back⟩ := descendSystemAlong (transition K sub) (transitionQuotient sub) hn D eq
  obtain ⟨_,_,T,bt,ts,hT⟩ := quant roots base rank B above sub
  let xs (i : Fin n) : globalChars p K B := ⟨x i,dx.some.continuous_adjacent i,dx.some.adjacent_mul (by omega) i⟩
  obtain ⟨inc,good⟩ := hT n hn xs
  let ys := fun i => pullChar (transition K inc) (xs i)
  have eqχ : χ = (fun i g => (ys i).val (transition K ts g)) := by
    funext i g
    exact (congrFun (back i) g).symm.trans (congrArg (x i) (tower17 inc ts g))
  rw [eqχ]
  exact pullZero17 (by omega) ys (transition K ts) (good dx)

theorem manuscriptRestricted {F : FiniteSubfield} [DecidableEq (Places F.1)]
    (e : placeEmbeddings F.1) (par : Odd p ∨ IsTotallyComplex F.1)
    (T : Set (Places F.1)) (roots : hasRoots F.1 p) (base : ↑(primesOverP F.1 p) ⊆ T)
    (rank : rankTwoConditions (p:=p) (fun v => e (.inl v)) T) :
    ∀ n, 3≤n → ∀ χ : Fin n → GalS F.1 T → ZMod p, MasseyDefined χ → MasseyContainsZero χ :=
  partTwoFromQuantitative _ (manuscriptQuantitative e par T) roots base rank
end PhaseSeventeen
#check @PhaseSeventeen.finiteSubstage
#print axioms PhaseSeventeen.finiteSubstage
#check @PhaseSeventeen.jointlyFaithful
#print axioms PhaseSeventeen.jointlyFaithful
#check @PhaseSeventeen.finiteFactor
#print axioms PhaseSeventeen.finiteFactor
#check @PhaseSeventeen.descendSystemAlong
#print axioms PhaseSeventeen.descendSystemAlong
#check @PhaseSeventeen.partTwoFromQuantitative
#print axioms PhaseSeventeen.partTwoFromQuantitative
#check @PhaseSeventeen.manuscriptRestricted
#print axioms PhaseSeventeen.manuscriptRestricted
