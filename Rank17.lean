import Uniform16
set_option maxHeartbeats 1900000
set_option linter.all false


namespace MasseyResearch
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
variable (loc : ∀ i, V →ₗ[K] P i)

def shaSpace := ⨅ i, LinearMap.ker (loc i)
def localLines (γ : V) := ⨅ i, (Submodule.span K {loc i γ}).comap (loc i)
def lineDen (γ : V) := Submodule.span K {γ} ⊔ shaSpace loc
abbrev obstructionSpace (γ : V) := ↥(localLines loc γ) ⧸ (lineDen loc γ).comap (localLines loc γ).subtype
theorem mem_localLines {γ x : V} : x ∈ localLines loc γ ↔ ∀ i, ∃ a : K, a • loc i γ = loc i x := by
  simp only [localLines,Submodule.mem_iInf,Submodule.mem_comap,Submodule.mem_span_singleton]
theorem mem_shaSpace {x : V} : x ∈ shaSpace loc ↔ ∀ i, loc i x = 0 := by
  simp only [shaSpace,Submodule.mem_iInf,LinearMap.mem_ker]
theorem selfLocal (γ : V) : γ ∈ localLines loc γ := (mem_localLines loc).mpr (fun _ => ⟨1,one_smul _ _⟩)
theorem den_le_lines (γ : V) : lineDen loc γ ≤ localLines loc γ := by
  apply sup_le
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (selfLocal loc γ)
  · intro x hx; exact (mem_localLines loc).mpr (fun i => ⟨0,by rw [zero_smul,(mem_shaSpace loc).mp hx i]⟩)

theorem normalizeClass {γ f : V} (ε : V →ₗ[K] W) (hf : f ∈ localLines loc γ)
    (det : ε f ∈ Submodule.span K {ε γ}) :
    ∃ c : K, f-c • γ ∈ localLines loc γ ∧ ε (f-c • γ)=0 ∧ c • γ ∈ lineDen loc γ := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp det
  refine ⟨c,(localLines loc γ).sub_mem hf ((localLines loc γ).smul_mem c (selfLocal loc γ)),?_,?_⟩
  · rw [map_sub,map_smul,hc,sub_self]
  · exact (show Submodule.span K {γ} ≤ lineDen loc γ from le_sup_left)
      (Submodule.mem_span_singleton.mpr ⟨c,rfl⟩)

theorem denominatorRank [FiniteDimensional K V] {γ : V} (h : γ ∉ shaSpace loc) :
    Module.finrank K (lineDen loc γ) = 1 + Module.finrank K (shaSpace loc) := by
  have h0 : γ ≠ 0 := fun e => h (e ▸ (shaSpace loc).zero_mem)
  have hd := (Submodule.disjoint_span_singleton_of_notMem h)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {γ}) (shaSpace loc)
  have bot : Submodule.span K {γ} ⊓ shaSpace loc = ⊥ := hd.symm.eq_bot
  rw [bot,finrank_bot,add_zero,finrank_span_singleton h0] at e
  exact e

theorem obstructionRank [FiniteDimensional K V] (γ : V) :
    Module.finrank K (obstructionSpace loc γ) + Module.finrank K (lineDen loc γ) =
    Module.finrank K (localLines loc γ) := by
  have e := ((lineDen loc γ).comap (localLines loc γ).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe (den_le_lines loc γ)).finrank_eq] at e
  exact e

theorem dimensionReduction [FiniteDimensional K V] (γ : V) (ε : V →ₗ[K] W)
    (positive : 0 < Module.finrank K (obstructionSpace loc γ))
    (detect : ∀ x ∈ localLines loc γ, ε x ∈ Submodule.span K {ε γ})
    (visible : ∀ x, ε x = ε γ → x ∉ shaSpace loc) :
    ∃ (f : V) (t₀ : K), f ∈ localLines loc γ ∧ ε f=0 ∧ t₀ ≠ 0 ∧
      ε (γ-t₀ • f)=ε γ ∧ localLines loc (γ-t₀ • f) < localLines loc γ ∧
      Module.finrank K (lineDen loc (γ-t₀ • f)) = Module.finrank K (lineDen loc γ) ∧
      Module.finrank K (obstructionSpace loc (γ-t₀ • f)) < Module.finrank K (obstructionSpace loc γ) := by
  classical
  obtain ⟨x,hx,hout⟩ : ∃ x ∈ localLines loc γ, x ∉ lineDen loc γ := by
    by_contra! h
    have e : lineDen loc γ = localLines loc γ := le_antisymm (den_le_lines loc γ) h
    have hr := obstructionRank loc γ
    have eqRank := congrArg (fun S : Submodule K V => Module.finrank K S) e
    change Module.finrank K (lineDen loc γ) = Module.finrank K (localLines loc γ) at eqRank
    omega
  obtain ⟨c,hf,he,hc⟩ := normalizeClass loc ε hx (detect x hx)
  let f := x-c • γ
  change f ∈ localLines loc γ at hf
  change ε f = 0 at he
  have hn : f ∉ shaSpace loc := by
    intro hs
    apply hout
    have hin : f ∈ lineDen loc γ := (show shaSpace loc ≤ lineDen loc γ from le_sup_right) hs
    simpa [f] using (lineDen loc γ).add_mem hin hc
  obtain ⟨i,hi⟩ : ∃ i, loc i f ≠ 0 := by simpa [mem_shaSpace] using hn
  obtain ⟨a,ha⟩ := (mem_localLines loc).mp hf i
  have ha0 : a ≠ 0 := by intro e;exact hi (by simpa [e] using ha.symm)
  let t₀ := a⁻¹
  let δ := γ-t₀ • f
  have hδ : ε δ = ε γ := by simp [δ,he]
  have kill : loc i δ = 0 := by simp [δ,t₀,← ha,smul_smul,ha0]
  have smaller : localLines loc δ < localLines loc γ := by
    apply lt_of_le_of_ne
    · intro y hy;apply (mem_localLines loc).mpr;intro j
      obtain ⟨b,hb⟩ := (mem_localLines loc).mp hf j
      obtain ⟨t,ht⟩ := (mem_localLines loc).mp hy j
      refine ⟨t*(1-t₀*b),?_⟩
      rw [← ht];simp only [δ,map_sub,map_smul,← hb,smul_smul]
      rw [← smul_smul,sub_smul,one_smul]
    · intro e
      have hbad : f ∈ localLines loc δ := e ▸ hf
      obtain ⟨t,ht⟩ := (mem_localLines loc).mp hbad i
      exact hi (by simpa [kill] using ht.symm)
  have equalDen : Module.finrank K (lineDen loc δ) = Module.finrank K (lineDen loc γ) := by
    rw [denominatorRank loc (visible δ hδ),denominatorRank loc (visible γ rfl)]
  refine ⟨f,t₀,hf,he,inv_ne_zero ha0,hδ,smaller,equalDen,?_⟩
  have h1 := obstructionRank loc δ
  have h2 := obstructionRank loc γ
  have hs := Submodule.finrank_lt_finrank_of_lt smaller
  change Module.finrank K (obstructionSpace loc δ) < _
  omega

end MasseyResearch




namespace MasseyResearch
open Finset
variable {P K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {W : P → Type*} [∀ p, AddCommGroup (W p)] [∀ p, Module K (W p)]

def detectionKernel (l : ∀ p, V →ₗ[K] W p) (A : Finset P) : Submodule K V :=
  ⨅ p ∈ A, LinearMap.ker (l p)

theorem detectingPrimes (l : ∀ p, V →ₗ[K] W p) (S : Set P) (F : Submodule K V)
    (detect : ∀ x ∉ F, ∃ p ∈ S, l p x ≠ 0 ∧ F ≤ LinearMap.ker (l p)) :
    ∃ A : Finset P, ↑A ⊆ S ∧ detectionKernel l A = F ∧
      A.card + Module.finrank K F ≤ Module.finrank K V := by
  classical
  let rec extend (A : Finset P) (allowed : ↑A ⊆ S) (le : F ≤ detectionKernel l A) :
      ∃ T : Finset P, ↑T ⊆ S ∧ detectionKernel l T = F ∧
        T.card + Module.finrank K F ≤ A.card + Module.finrank K (detectionKernel l A) := by
    by_cases eq : detectionKernel l A = F
    · exact ⟨A,allowed,eq,by rw [eq]⟩
    · obtain ⟨x,hx,hout⟩ : ∃ x ∈ detectionKernel l A, x ∉ F := by
        by_contra! h;exact eq (le_antisymm h le)
      obtain ⟨p,hp,hit,stable⟩ := detect x hout
      have inter : detectionKernel l (insert p A) = LinearMap.ker (l p) ⊓ detectionKernel l A := by
        ext y;simp [detectionKernel,Submodule.mem_iInf]
      have every : ∀ j ∈ A, l j x=0 := by simpa [detectionKernel,Submodule.mem_iInf] using hx
      have fresh : p ∉ A := fun h => hit (every p h)
      have strict : detectionKernel l (insert p A) < detectionKernel l A := by
        rw [inter];apply lt_of_le_of_ne inf_le_right
        intro e
        exact hit ((show x ∈ LinearMap.ker (l p) ⊓ detectionKernel l A from e.ge hx).1)
      have drop := Submodule.finrank_lt_finrank_of_lt strict
      obtain ⟨T,hT,done,bound⟩ := extend (insert p A) (by intro y hy;rcases Finset.mem_insert.mp hy with rfl|hy;exact hp;exact allowed hy)
        (by rw [inter];exact le_inf stable le)
      exact ⟨T,hT,done,by rw [Finset.card_insert_of_notMem fresh] at bound;omega⟩
  termination_by Module.finrank K (detectionKernel l A)
  obtain ⟨T,hT,eq,bound⟩ := extend ∅ (by simp) (by simp [detectionKernel])
  have h := Submodule.finrank_le (detectionKernel l (∅ : Finset P))
  simp only [Finset.card_empty,zero_add] at bound
  exact ⟨T,hT,eq,bound.trans h⟩

/-- The two detection stages, for one nonzero first character. The second
coefficient space may depend on the selected first-stage ramification set. -/
theorem twoStageBound [DecidableEq P] (B : Finset P) (S : Set P) (d : ℕ)
    (detected : Finset P → Prop) (sees : P → Prop)
    (first : ∃ A : Finset P, ↑A ⊆ S ∧ A.card+1 ≤ d ∧ detected A)
    (visiblePrime : ∀ A : Finset P, ↑A ⊆ S → A.card+1 ≤ d → ∃ q ∈ S, q ∉ B ∪ A ∧ sees q)
    (dimAt : Finset P → ℕ) (admissible : Finset P → Prop)
    (growth : ∀ (A : Finset P) q, ↑A ⊆ S → q ∈ S → dimAt (insert q (B ∪ A)) ≤ d+A.card+1)
    (second : ∀ (A : Finset P) q, ↑A ⊆ S → A.card+1 ≤ d → q ∈ S → q ∉ B ∪ A → detected A → sees q →
      ∃ T : Finset P, ↑T ⊆ S ∧ T.card ≤ dimAt (insert q (B ∪ A)) ∧ admissible (insert q (B ∪ A) ∪ T))
    (base : ↑B ⊆ S) :
    ∃ U : Finset P, B ⊆ U ∧ ↑U ⊆ S ∧ (U \ B).card ≤ 3*d ∧ admissible U := by
  obtain ⟨A,hA,hcard,hdet⟩ := first
  obtain ⟨q,hq,hfresh,hsees⟩ := visiblePrime A hA hcard
  obtain ⟨T,hT,hsize,good⟩ := second A q hA hcard hq hfresh hdet hsees
  have grow := growth A q hA hq
  refine ⟨_,?_,?_,?_,good⟩
  · intro p hp;exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ hp))
  · intro p hp
    simp only [mem_coe,mem_union,mem_insert] at hp
    rcases hp with (rfl|h|h)|h
    · exact hq
    · exact base h
    · exact hA h
    · exact hT h
  · have inc : (insert q (B ∪ A) ∪ T) \ B ⊆ insert q A ∪ T := by
      intro p hp;simp_all only [mem_sdiff,mem_union,mem_insert];tauto
    have e := card_le_card inc
    have e' := card_union_le (insert q A) T
    have e'' := card_insert_le q A
    omega

theorem commonStage {C J : Type*} [Fintype C] [Nonempty C] [DecidableEq P]
    (B : Finset P) (S : Set P) (U : C → Finset P)
    (inside : ∀ a, B ⊆ U a ∧ ↑(U a) ⊆ S)
    (works : Finset P → C → ℕ → J → Prop)
    (each : ∀ a n, 3 ≤ n → ∀ j, works (U a) a n j)
    (inflate : ∀ {X Y}, X ⊆ Y → ↑Y ⊆ S → ∀ a n j, works X a n j → works Y a n j) :
    ∃ T : Finset P, B ⊆ T ∧ ↑T ⊆ S ∧ ∀ a n, 3 ≤ n → ∀ j, works T a n j := by
  classical
  let T := univ.biUnion U
  have incl (a : C) : U a ⊆ T := fun _ hx => mem_biUnion.mpr ⟨a,mem_univ _,hx⟩
  have sub : ↑T ⊆ S := by
    intro p hp;obtain ⟨a,_,ha⟩ := mem_biUnion.mp hp;exact (inside a).2 ha
  exact ⟨T,(inside (Classical.arbitrary C)).1.trans (incl _),sub,
    fun a n hn j => inflate (incl a) sub a n j (each a n hn j)⟩
end MasseyResearch



namespace MasseyResearch
variable {P K V : Type*} [DecidableEq P] [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {W : P → Type*} [∀ p, AddCommGroup (W p)] [∀ p, Module K (W p)]
/-- Arithmetic inputs are prime detection on the two actual vector spaces,
one visible prime, tame dimension growth, and uniform success at detected stages. -/
theorem fixedCharacterBound (a : V) (ha : a ≠ 0) (B : Finset P) (S : Set P) (base : ↑B ⊆ S)
    (l : ∀ p, V →ₗ[K] W p)
    (firstDetect : ∀ x ∉ Submodule.span K {a}, ∃ p ∈ {p | p ∈ S ∧ p ∉ B}, l p x ≠ 0 ∧ Submodule.span K {a} ≤ LinearMap.ker (l p))
    (visible : ∀ A : Finset P, ↑A ⊆ S → A.card+1 ≤ Module.finrank K V →
      ∃ q ∈ S, q ∉ B ∪ A ∧ l q a ≠ 0)
    (X : Finset P → Type*) [∀ U, AddCommGroup (X U)] [∀ U, Module K (X U)] [∀ U, FiniteDimensional K (X U)]
    (m : ∀ U p, X U →ₗ[K] W p)
    (growth : ∀ (A : Finset P) q, ↑A ⊆ S → q ∈ S →
      Module.finrank K (X (insert q (B ∪ A))) ≤ Module.finrank K V + A.card+1)
    (secondDetect : ∀ (A : Finset P) q, ↑A ⊆ {p | p ∈ S ∧ p ∉ B} →
      detectionKernel l A = Submodule.span K {a} → q ∈ S → q ∉ B ∪ A → l q a ≠ 0 →
      let U := insert q (B ∪ A)
      ∀ x : X U, x ≠ 0 → ∃ p ∈ {p | p ∈ S ∧ p ∉ U ∧ l p a ≠ 0}, m U p x ≠ 0)
    (good : Finset P → Prop)
    (sound : ∀ (A : Finset P) q (T : Finset P), ↑A ⊆ {p | p ∈ S ∧ p ∉ B} → q ∈ S → q ∉ B ∪ A →
      detectionKernel l A = Submodule.span K {a} → l q a ≠ 0 → ↑T ⊆ {p | p ∈ S ∧ p ∉ insert q (B ∪ A) ∧ l p a ≠ 0} →
      detectionKernel (m (insert q (B ∪ A))) T = ⊥ → good (insert q (B ∪ A) ∪ T)) :
    ∃ U : Finset P, B ⊆ U ∧ ↑U ⊆ S ∧ (U \ B).card ≤ 3 * Module.finrank K V ∧ good U := by
  apply twoStageBound B S _ (fun A => detectionKernel l A = Submodule.span K {a} ∧ ↑A ⊆ {p | p ∈ S ∧ p ∉ B}) (fun q => l q a ≠ 0) _ visible
    (fun U => Module.finrank K (X U)) good growth _ base
  · obtain ⟨A,hA,eq,bound⟩ := detectingPrimes l {p | p ∈ S ∧ p ∉ B} (Submodule.span K {a}) firstDetect
    exact ⟨A,fun p hp => (hA hp).1,by simpa only [finrank_span_singleton ha] using bound,eq,hA⟩
  · intro A q hA _ hq hf hdet hv
    let U := insert q (B ∪ A)
    let eligible : Set P := {p | p ∈ S ∧ p ∉ U ∧ l p a ≠ 0}
    have det : ∀ x ∉ (⊥ : Submodule K (X U)), ∃ p ∈ eligible, m U p x ≠ 0 ∧ ⊥ ≤ LinearMap.ker (m U p) := by
      intro x hx;obtain ⟨p,hp,hit⟩ := secondDetect A q hdet.2 hdet.1 hq hf hv x hx
      exact ⟨p,hp,hit,bot_le⟩
    obtain ⟨T,hT,eq,bound⟩ := detectingPrimes (m U) eligible ⊥ det
    exact ⟨T,fun p hp => (hT hp).1,by simpa using bound,sound A q T hdet.2 hq hf hdet.1 hv hT eq⟩

theorem uniformStages [Fintype V] (B : Finset P) (S : Set P) (base : ↑B ⊆ S)
    (ok : Finset P → (n : ℕ) → (Fin n → V) → Prop)
    (first : ∀ a : V, a ≠ 0 → ∃ U : Finset P, B ⊆ U ∧ ↑U ⊆ S ∧
      (U \ B).card ≤ 3*Module.finrank K V ∧ ∀ n (hn : 3 ≤ n) (x : Fin n → V), x ⟨0,by omega⟩ = a → ok U n x)
    (zero : ∀ n (hn : 3 ≤ n) (x : Fin n → V), x ⟨0,by omega⟩ = 0 → ok B n x)
    (inflate : ∀ U T : Finset P, U ⊆ T → ↑T ⊆ S → ∀ n x, ok U n x → ok T n x) :
    ∃ U : V → Finset P, (∀ a, B ⊆ U a ∧ ↑(U a) ⊆ S ∧ ((U a) \ B).card ≤ 3*Module.finrank K V ∧
      ∀ n (hn : 3 ≤ n) (x : Fin n → V), x ⟨0,by omega⟩ = a → ok (U a) n x) ∧
      ∃ T : Finset P, B ⊆ T ∧ ↑T ⊆ S ∧ ∀ n, 3 ≤ n → ∀ x : Fin n → V, ok T n x := by
  classical
  have per (a : V) := first a
  have allStages (a : V) : ∃ U : Finset P, B ⊆ U ∧ ↑U ⊆ S ∧
      (U \ B).card ≤ 3*Module.finrank K V ∧ ∀ n (hn : 3 ≤ n) (x : Fin n → V), x ⟨0,by omega⟩ = a → ok U n x := by
    by_cases e : a=0
    · subst a;exact ⟨B,by rfl,base,by simp,zero⟩
    · exact per a e
  choose U h using allStages
  let T := Finset.univ.biUnion U
  have inc (a : V) : U a ⊆ T := fun _ hp => Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hp⟩
  have sub : ↑T ⊆ S := by intro p hp;obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hp;exact (h a).2.1 ha
  exact ⟨U,h,T,(h 0).1.trans (inc 0),sub,fun n hn x =>
    inflate _ T (inc (x ⟨0,by omega⟩)) sub n x ((h _).2.2.2 n hn x rfl)⟩
end MasseyResearch





open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
def exponentHOneModule (ann : ∀ x : M,p • x=0) : Module (ZMod p) (H1 G M) :=
  AddCommGroup.zmodModule (fun x => by
    obtain ⟨f,hf⟩ := QuotientAddGroup.mk_surjective x
    have zero : p • f=0 := Subtype.ext (funext fun g => ann (f.val g))
    exact ((congrArg (fun z : H1 G M => p • z) (show H1pi G M f=x from hf).symm).trans
      ((map_nsmul (H1pi G M) p f).symm.trans ((congrArg (H1pi G M) zero).trans (H1pi G M).map_zero))))
end
end MasseyResearch

open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Y : Type) [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] (ann : ∀ y : Y,p • y=0)
variable {J : Type} {L : J → Type} [∀ i,Group (L i)] [∀ i,TopologicalSpace (L i)] [∀ i, IsTopologicalGroup (L i)] (r : ∀ i,L i →ₜ* G)
variable [act : DistribMulAction G Y] [ct : ContinuousSMul G Y]

-- Keep the family and its dependent scalar instances together.
def localizationRank (z : H1 G Y) : ℕ := by
  letI : Module (ZMod p) (H1 G Y) := exponentHOneModule Y ann
  letI (j : J) := restrictAction Y (r j)
  letI (j : J) : ContinuousSMul (L j) Y :=
    ⟨(continuous_smul (M:=G) (X:=Y)).comp (((r j).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let T (j : J) := H1 (L j) Y
  letI (j : J) : Module (ZMod p) (T j) := exponentHOneModule Y ann
  let loc (j : J) : H1 G Y →ₗ[ZMod p] T j :=
    {localRestrictionOne (M:=Y) (r j) with map_smul' := ZMod.map_smul (localRestrictionOne (M:=Y) (r j))}
  exact Module.finrank (ZMod p) (obstructionSpace loc z)

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
variable {T : J → Type*} [∀ j,AddCommGroup (T j)] [∀ j,Module (ZMod p) (T j)]
theorem strictRankOfCancellation (loc : ∀ j,V →ₗ[ZMod p] T j) (γ f δ : V)
    (hf : f ∈ localLines loc γ) (hd : δ∈localLines loc γ)
    (j : J) (nz : loc j f≠0) (kill : loc j δ=0)
    (old : γ∉shaSpace loc) (new : δ∉shaSpace loc) :
    Module.finrank (ZMod p) (obstructionSpace loc δ) < Module.finrank (ZMod p) (obstructionSpace loc γ) := by
  have lt : localLines loc δ < localLines loc γ := by
    apply lt_of_le_of_ne
    · intro x hx;apply (mem_localLines loc).mpr;intro i
      obtain ⟨a,ha⟩ := (mem_localLines loc).mp hx i
      obtain ⟨b,hb⟩ := (mem_localLines loc).mp hd i
      exact ⟨a*b,(mul_smul a b _).trans ((congrArg (fun v => a • v) hb).trans ha)⟩
    · intro eq
      obtain ⟨a,ha⟩ := (mem_localLines loc).mp (eq.symm ▸ hf : f∈localLines loc δ) j
      exact nz (ha.symm.trans ((congrArg (fun v => a • v) kill).trans (smul_zero _)))
  have l := Submodule.finrank_lt_finrank_of_lt lt
  have d := (denominatorRank loc old).trans (denominatorRank loc new).symm
  have a := obstructionRank loc γ
  have b := obstructionRank loc δ
  omega

theorem localClassRankDrop [Finite (H1 G Y)] (γ f : H1 G Y) (k : ℕ)
    (lines : ∀ j, ∃ m : ℕ, localRestrictionOne (r j) f=m • localRestrictionOne (r j) γ)
    (j : J) (nz : localRestrictionOne (r j) f≠0) (kill : localRestrictionOne (r j) (γ-k • f)=0)
    (q : J) (old : localRestrictionOne (r q) γ≠0) (new : localRestrictionOne (r q) (γ-k • f)≠0) :
    localizationRank Y ann r (γ-k • f) < localizationRank Y ann r γ := by
  letI (j : J) := restrictAction Y (r j)
  letI (j : J) : ContinuousSMul (L j) Y :=
    ⟨(continuous_smul (M:=G) (X:=Y)).comp (((r j).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let T (j : J) := H1 (L j) Y
  letI (j : J) : Module (ZMod p) (T j) := exponentHOneModule Y ann
  letI : Module (ZMod p) (H1 G Y) := exponentHOneModule Y ann
  haveI : FiniteDimensional (ZMod p) (H1 G Y) := Module.Finite.of_finite
  let loc (j : J) : H1 G Y →ₗ[ZMod p] T j :=
    {localRestrictionOne (M:=Y) (r j) with map_smul' := ZMod.map_smul (localRestrictionOne (M:=Y) (r j))}
  have hf : f∈localLines loc γ := (mem_localLines loc).mpr (fun i => by
    obtain ⟨m,hm⟩ := lines i
    exact ⟨(m:ZMod p),(Nat.cast_smul_eq_nsmul (ZMod p) m (loc i γ)).trans hm.symm⟩)
  exact strictRankOfCancellation loc γ f _ hf ((localLines loc γ).sub_mem (selfLocal loc γ) ((localLines loc γ).nsmul_mem hf k)) j nz kill
    (fun mem => old ((mem_shaSpace loc).mp mem q)) (fun mem => new ((mem_shaSpace loc).mp mem q))

end
end MasseyResearch



open TauCeti TauCeti.ContCohomology
namespace MasseyResearch
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {p : ℕ} [Fact p.Prime] (Y : Type) [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y]
variable (ann : ∀ y : Y,p • y=0) {J : Type} {L : J → Type} [∀ i,Group (L i)] [∀ i,TopologicalSpace (L i)] [∀ i,IsTopologicalGroup (L i)] (r : ∀ i,L i →ₜ* G)
abbrev actionContinuous (a : DistribMulAction G Y) := letI := a; ContinuousSMul G Y
abbrev cocyclesForAction (a : DistribMulAction G Y) (ct : actionContinuous Y a) :=
  letI := a; letI := ct; ↥(Z1 G Y)
def cocycleRankAtAction (a : DistribMulAction G Y) (ct : actionContinuous Y a) (f : cocyclesForAction Y a ct) : ℕ := by
  letI := a;letI : ContinuousSMul G Y := ct
  exact localizationRank Y ann r (H1pi G Y f)
theorem transportCocycleRank (a b : DistribMulAction G Y) (ca : actionContinuous Y a) (cb : actionContinuous Y b)
    (f : cocyclesForAction Y a ca) (z : cocyclesForAction Y b cb) (same : a=b) (point : f.val=z.val) :
    cocycleRankAtAction Y ann r a ca f=cocycleRankAtAction Y ann r b cb z := by
  subst b
  have eq : f=z := Subtype.ext point
  subst z;rfl
theorem actionExtAt (a b : DistribMulAction G Y) (agree : a.smul=b.smul) : a=b := by
  rcases a with @⟨@⟨@⟨@⟨u⟩,_⟩,_⟩,_,_⟩
  rcases b with @⟨@⟨@⟨@⟨v⟩,_⟩,_⟩,_,_⟩
  change u=v at agree
  subst v;rfl
end
end MasseyResearch


#check @MasseyResearch.normalizeClass
#print axioms MasseyResearch.normalizeClass
#check @MasseyResearch.dimensionReduction
#print axioms MasseyResearch.dimensionReduction
#check @MasseyResearch.detectingPrimes
#print axioms MasseyResearch.detectingPrimes
#check @MasseyResearch.fixedCharacterBound
#print axioms MasseyResearch.fixedCharacterBound
#check @MasseyResearch.exponentHOneModule
#print axioms MasseyResearch.exponentHOneModule
#check @MasseyResearch.strictRankOfCancellation
#print axioms MasseyResearch.strictRankOfCancellation
#check @MasseyResearch.localClassRankDrop
#print axioms MasseyResearch.localClassRankDrop
#check @MasseyResearch.transportCocycleRank
#print axioms MasseyResearch.transportCocycleRank
