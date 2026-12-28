module
public import SingleControl.Translations
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Recovering a common level trace from class packets

The availability input concerns individual classes and both signs.
Oriented copies have the same sign here. A finite sum over disjoint
classes therefore produces the common trace on all inverse branches.
No reversal or bracket realization is asserted by this module.
-/
@[expose] public noncomputable section
namespace SingleControl.Separate
open Set LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Inlet SingleControl.Inlet.Band

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {t l r : ℝ}
    {P : Type} {Y : ℝ → ℝ} {V : P → ℝ → ℝ × ℝ} {L : Finset P}

theorem tied_orientation {B : Band p t} {i j : Fibre p t} {u : ℝ}
    (hu : u ∈ Ioo B.low B.high) (h : B.Tied i j Y V L u) :
    Real.sign (deriv p.u (B.a j u) / deriv p.u (B.a i u)) = 1 := by
  rw [(B.equal_slopes i j hu h.1 h.2.1).1,div_self (B.slope_ne j hu),Real.sign_one]

/-- Choose one representative from each actual tuple fibre. -/
theorem class_representatives (B : Band p t) (Y : ℝ → ℝ) (V : P → ℝ → ℝ × ℝ)
    (L : Finset P) (v : ℝ) :
    ∃ R : Finset (Fibre p t), ∀ j, ∃! i, i ∈ R ∧ B.Tied i j Y V L v := by
  classical
  let _ : Fintype (Fibre p t) :=
    (finite_level p (B.positive.trans B.centre.1) (B.regular t B.centre)).fintype
  let T := fun i : Fibre p t =>
    (B.W i v,B.Xtest i Y v,fun k : {k // k ∈ L} => B.probe i (V k.val) v)
  let π : Fibre p t → Set.range T := fun i => ⟨T i,i,rfl⟩
  let σ : Set.range T → Fibre p t := fun z => z.property.choose
  have he (i j : Fibre p t) : B.Tied i j Y V L v ↔ π i = π j := by
    constructor
    · rintro ⟨hw,hx,hv⟩
      exact Subtype.ext (Prod.ext hw (Prod.ext hx (funext fun k => hv _ k.property)))
    · intro h
      have ht : T i = T j := congrArg Subtype.val h
      exact ⟨congrArg Prod.fst ht,congrArg Prod.fst (congrArg Prod.snd ht),
        fun k hk => congrFun (congrArg Prod.snd (congrArg Prod.snd ht)) ⟨k,hk⟩⟩
  have hinv (z : Set.range T) : π (σ z) = z := Subtype.ext z.property.choose_spec
  refine ⟨Finset.univ.image (fun i => σ (π i)),fun j => ?_⟩
  refine ⟨σ (π j),⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,
    (he _ _).mpr (hinv _)⟩,?_⟩
  rintro i ⟨hi,ht⟩
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
  exact congrArg σ ((hinv (π k)).symm.trans ((he _ _).mp ht))

/-- The class packets in this statement are the explicit signed-copy input.
The resulting common inlet trace has the factor required before the normal
speed is squared in the Dirichlet lift. -/
theorem level_trace_of_packets (B : Band p t) (hlr : l < r)
    (hs : Ioo l r ⊆ Ioo B.low B.high)
    (stable : ∀ i j, ∀ u ∈ Ioo l r, ∀ v ∈ Ioo l r,
      B.Tied i j Y V L u ↔ B.Tied i j Y V L v)
    (A : Set (ℝ → ℝ)) (hadd : ∀ f ∈ A, ∀ g ∈ A, f + g ∈ A)
    (hzero : (0 : ℝ → ℝ) ∈ A) (q : ℝ → ℝ) (hq : tsupport q ⊆ Ioo l r)
    (hpacket : ∀ i, ∃ f ∈ A, (∀ s, p.u s ∉ Ioo l r → f s = 0) ∧
      ∀ j, ∀ u ∈ Ioo l r,
        (B.Tied i j Y V L u → f (B.a j u) =
          Real.sign (deriv p.u (B.a j u) / deriv p.u (B.a i u)) * (u * q u)) ∧
        (¬ B.Tied i j Y V L u → f (B.a j u) = 0)) :
    (fun s => p.u s * q (p.u s)) ∈ A := by
  classical
  choose f hf hoff hclass using hpacket
  obtain ⟨v,hv⟩ := nonempty_Ioo.mpr hlr
  obtain ⟨R,hR⟩ := class_representatives B Y V L v
  have hsum (S : Finset (Fibre p t)) : (∑ i ∈ S, f i) ∈ A := by
    induction S using Finset.induction_on with
    | empty => simpa using hzero
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact hadd _ (hf i) _ ih
  suffices heq : (∑ i ∈ R, f i) = (fun s => p.u s * q (p.u s)) from heq ▸ hsum R
  funext s
  rw [Finset.sum_apply]
  by_cases hu : p.u s ∈ Ioo l r
  · obtain ⟨j,hj⟩ := B.cover _ (hs hu) s rfl
    obtain ⟨i,⟨hi,ht⟩,huniq⟩ := hR j
    rw [Finset.sum_eq_single_of_mem i hi]
    · have he := (stable i j _ hu _ hv).mpr ht
      have hval := (hclass i j _ hu).1 he
      rw [tied_orientation (hs hu) he,one_mul,hj] at hval
      exact hval
    · intro k hk hne
      have hnt : ¬ B.Tied k j Y V L (p.u s) :=
        fun h => hne (huniq k ⟨hk,(stable k j _ hu _ hv).mp h⟩)
      have hval := (hclass k j _ hu).2 hnt
      rwa [hj] at hval
  · have hz : q (p.u s) = 0 := by
      by_contra hn
      exact hu (hq (subset_closure (show p.u s ∈ Function.support q from hn)))
    rw [hz,mul_zero]
    exact Finset.sum_eq_zero fun i _ => hoff i s hu

open scoped ContDiff Topology

theorem branch_open (B : Band p t) (hs : Ioo l r ⊆ Ioo B.low B.high)
    (i : Fibre p t) : IsOpen (B.a i '' Ioo l r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u,hu,rfl⟩
  have hd := ((B.smooth i).contDiffAt (isOpen_Ioo.mem_nhds (hs hu))).hasStrictDerivAt (by simp)
  have hn : deriv (B.a i) u ≠ 0 := right_ne_zero_of_mul
    ((B.inverse_slope i (hs hu)).trans_ne one_ne_zero)
  rw [← hd.map_nhds_eq hn]
  exact Filter.image_mem_map (isOpen_Ioo.mem_nhds hu)

/-- A smooth compact height profile can be used as an arclength test on
one chosen branch. Extension by zero is smooth since the pullback support
is contained in a compact subset of the open branch. -/
theorem branch_test (B : Band p t) (hs : Ioo l r ⊆ Ioo B.low B.high)
    (i : Fibre p t) {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (hk : tsupport q ⊆ Ioo l r) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ B.a i '' Ioo l r ∧ ∀ u ∈ Ioo l r, φ (B.a i u) = u * q u := by
  let J := B.a i '' Ioo l r
  let K := B.a i '' tsupport q
  let f := fun s => p.u s * q (p.u s)
  let φ := J.indicator f
  have hf : ContDiff ℝ ∞ f := p.smooth_u.mul (hq.comp p.smooth_u)
  have hc : IsCompact (tsupport q) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport q) (hk.trans Ioo_subset_Icc_self)
  have hK : IsCompact K := hc.image_of_continuousOn
    ((B.smooth i).continuousOn.mono (hk.trans hs))
  have hJ : K ⊆ J := image_mono hk
  have he (u : ℝ) (hu : u ∈ Ioo l r) : φ (B.a i u) = u * q u := by
    unfold φ
    rw [indicator_of_mem (show B.a i u ∈ J from mem_image_of_mem _ hu)]
    simp only [f,B.right u (hs hu) i]
  have hsub : Function.support φ ⊆ K := by
    intro s h
    have hm : s ∈ J := by_contra fun hn => h (indicator_of_notMem hn f)
    obtain ⟨u,hu,rfl⟩ := hm
    refine ⟨u,subset_closure (show u ∈ Function.support q from ?_),rfl⟩
    intro hz
    exact h (by rw [he u hu,hz,mul_zero])
  refine ⟨φ,contDiff_iff_contDiffAt.mpr ?_,HasCompactSupport.of_support_subset_isCompact hK hsub,
    (closure_minimal hsub hK.isClosed).trans hJ,he⟩
  intro s
  by_cases hm : s ∈ J
  · exact hf.contDiffAt.congr_of_eventuallyEq
      (((branch_open B hs i).eventually_mem hm).mono fun _ h => indicator_of_mem h f)
  · have ho : s ∈ Kᶜ := fun h => hm (hJ h)
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      ((hK.isClosed.isOpen_compl.eventually_mem ho).mono fun _ h =>
        Function.notMem_support.mp fun hg => h (hsub hg))

/-- The full class-packet premise uses only smooth compact traces in
arclength. The reduction to the common trace retains its sign and support. -/
theorem level_trace_of_class_tests (B : Band p t) (hlr : l < r)
    (hs : Ioo l r ⊆ Ioo B.low B.high)
    (stable : ∀ i j, ∀ u ∈ Ioo l r, ∀ v ∈ Ioo l r,
      B.Tied i j Y V L u ↔ B.Tied i j Y V L v)
    (A : Set (ℝ → ℝ)) (hadd : ∀ f ∈ A, ∀ g ∈ A, f + g ∈ A)
    (hzero : (0 : ℝ → ℝ) ∈ A) (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hk : tsupport q ⊆ Ioo l r)
    (hpacket : ∀ i, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B.a i '' Ioo l r →
      ∃ f ∈ A, (∀ s, p.u s ∉ Ioo l r → f s = 0) ∧ ∀ j, ∀ u ∈ Ioo l r,
        (B.Tied i j Y V L u → f (B.a j u) =
          Real.sign (deriv p.u (B.a j u) / deriv p.u (B.a i u)) * φ (B.a i u)) ∧
        (¬ B.Tied i j Y V L u → f (B.a j u) = 0)) :
    (fun s => p.u s * q (p.u s)) ∈ A := by
  apply level_trace_of_packets B hlr hs stable A hadd hzero q hk
  intro i
  obtain ⟨φ,hd,hc,hsupp,he⟩ := branch_test B hs i hq hk
  obtain ⟨f,hf,hoff,hclass⟩ := hpacket i φ hd hc hsupp
  refine ⟨f,hf,hoff,fun j u hu => ⟨fun ht => ?_,(hclass j u hu).2⟩⟩
  rw [(hclass j u hu).1 ht,he u hu]

/-- Each class may require its own initial shrinking about the prescribed
height. Finiteness yields one interval for all classes and all level tests. -/
theorem local_level_traces (B : Band p t) {v : ℝ} (hv : v ∈ Ioo l r)
    (hs : Ioo l r ⊆ Ioo B.low B.high)
    (stable : ∀ i j, ∀ u ∈ Ioo l r, ∀ w ∈ Ioo l r,
      B.Tied i j Y V L u ↔ B.Tied i j Y V L w)
    (A : Set (ℝ → ℝ)) (hadd : ∀ f ∈ A, ∀ g ∈ A, f + g ∈ A)
    (hzero : (0 : ℝ → ℝ) ∈ A)
    (hpacket : ∀ i, ∃ a b, v ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l r ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B.a i '' Ioo a b →
      ∃ f ∈ A, (∀ s, p.u s ∉ Ioo a b → f s = 0) ∧ ∀ j, ∀ u ∈ Ioo a b,
        (B.Tied i j Y V L u → f (B.a j u) =
          Real.sign (deriv p.u (B.a j u) / deriv p.u (B.a i u)) * φ (B.a i u)) ∧
        (¬ B.Tied i j Y V L u → f (B.a j u) = 0)) :
    ∃ m n, v ∈ Ioo m n ∧ Ioo m n ⊆ Ioo l r ∧
      ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → tsupport q ⊆ Ioo m n →
        (fun s => p.u s * q (p.u s)) ∈ A := by
  classical
  let _ : Fintype (Fibre p t) :=
    (finite_level p (B.positive.trans B.centre.1) (B.regular t B.centre)).fintype
  choose a b ha hb ht using hpacket
  have hnh : ∀ᶠ u in 𝓝 v, ∀ i, u ∈ Ioo (a i) (b i) :=
    Filter.eventually_all.mpr fun i => isOpen_Ioo.eventually_mem (ha i)
  obtain ⟨m,n,hm,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (isOpen_Ioo.mem_nhds hv) hnh)
  have hmn : Ioo m n ⊆ Ioo l r := hsub.trans inter_subset_left
  refine ⟨m,n,hm,hmn,fun q hq hk => ?_⟩
  refine level_trace_of_packets B (hm.1.trans hm.2) (hmn.trans hs)
    (fun i j u hu w hw => stable i j u (hmn hu) w (hmn hw)) A hadd hzero q hk ?_
  intro i
  have hu : Ioo m n ⊆ Ioo (a i) (b i) := fun _ hx => (hsub hx).2 i
  have hs' := (hb i).trans hs
  obtain ⟨φ,hd,hc,hφ,he⟩ := branch_test B hs' i hq (hk.trans hu)
  obtain ⟨f,hf,hoff,hclass⟩ := ht i φ hd hc hφ
  refine ⟨f,hf,?_,fun j u hx => ⟨fun h => ?_,(hclass j u (hu hx)).2⟩⟩
  · intro s h
    by_cases hx : p.u s ∈ Ioo (a i) (b i)
    · obtain ⟨j,hj⟩ := B.cover _ (hs' hx) s rfl
      have hz : q (p.u s) = 0 := image_eq_zero_of_notMem_tsupport fun h' => h (hk h')
      rcases hclass j _ hx with ⟨h₁,h₂⟩
      rw [hj,he _ hx,hz,mul_zero,mul_zero] at h₁
      rw [hj] at h₂
      exact Classical.byCases h₁ h₂
    · exact hoff s hx
  · rw [(hclass j _ (hu hx)).1 h,he _ (hu hx)]

/-- Equality before any additional probe has been introduced. -/
def baseTied (B : Band p t) (Y : ℝ → ℝ) (i j : Fibre p t) (u : ℝ) : Prop :=
  B.W i u = B.W j u ∧ B.Xtest i Y u = B.Xtest j Y u

/-- The separate packet input for the empty additional list. It is
stated only on intervals of stable coincidences and allows further
shrinking separately for every class. No bracket appears in this input. -/
def BasePackets (B : Band p t) (Y : ℝ → ℝ) (A : Set (ℝ → ℝ)) : Prop :=
  ∀ l r, l < r → Ioo l r ⊆ Ioo B.low B.high →
    (∀ i j, EqOn (B.W i) (B.W j) (Ioo l r) ∨ ∀ u ∈ Ioo l r, B.W i u ≠ B.W j u) →
    (∀ i j, ∀ u ∈ Ioo l r, ∀ w ∈ Ioo l r, baseTied B Y i j u ↔ baseTied B Y i j w) →
    ∀ v ∈ Ioo l r, ∀ i, ∃ a b, v ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l r ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B.a i '' Ioo a b →
      ∃ f ∈ A, (∀ s, p.u s ∉ Ioo a b → f s = 0) ∧ ∀ j, ∀ u ∈ Ioo a b,
        (baseTied B Y i j u → f (B.a j u) =
          Real.sign (deriv p.u (B.a j u) / deriv p.u (B.a i u)) * φ (B.a i u)) ∧
        (¬ baseTied B Y i j u → f (B.a j u) = 0)

/-- Obtain the signed inputs to all level brackets on a common
subinterval using only classes defined by the weight and X. -/
theorem base_level_traces (B : Band p t) (hY : ContinuousOn Y (Ioo 0 c.L))
    (A : Set (ℝ → ℝ)) (hadd : ∀ f ∈ A, ∀ g ∈ A, f + g ∈ A)
    (hzero : (0 : ℝ → ℝ) ∈ A) (hpacket : BasePackets B Y A) :
    ∃ m n : ℝ, m < n ∧ Ioo m n ⊆ Ioo B.low B.high ∧
      ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → tsupport q ⊆ Ioo m n →
        (fun s => p.u s * q (p.u s)) ∈ A := by
  let V₀ : Empty → ℝ → ℝ × ℝ := Empty.elim
  obtain ⟨l,r,hlr,hs,L₀,h⟩ := B.standard_selection (V := V₀) hY (fun k => k.elim)
  obtain ⟨v,hv⟩ := nonempty_Ioo.mpr hlr
  have hbase (i j : Fibre p t) (u : ℝ) :
      baseTied B Y i j u ↔ B.Tied i j Y V₀ L₀ u :=
    ⟨fun h => ⟨h.1,h.2,fun k => k.elim⟩,fun h => ⟨h.1,h.2.1⟩⟩
  have stable (i j : Fibre p t) (u) (hu : u ∈ Ioo l r) (w) (hw : w ∈ Ioo l r) :=
    ((h i j).2 u hu).trans ((h i j).2 w hw).symm
  have hp := hpacket l r hlr hs (fun i j => (h i j).1)
    (fun i j u hu w hw => (hbase i j u).trans
      ((stable i j u hu w hw).trans (hbase i j w).symm)) v hv
  simp only [hbase] at hp
  obtain ⟨m,n,hm,hi,ha⟩ := local_level_traces B hv hs stable A hadd hzero hp
  exact ⟨m,n,hm.1.trans hm.2,hi.trans hs,ha⟩

end SingleControl.Separate
