module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Concentration

@[expose] public section

/-!
# Genuine smooth lattice periodization in the plane

The periodization is the actual sum of integer-lattice translates. Compact
support proves local finiteness, so the finite-support sum never relies on
its fallback value for an infinite support. Smoothness and differentiation
are obtained from actual finite sums on neighborhoods. The ambient plane
uses its product maximum norm throughout.
-/

open Set Filter MeasureTheory
open scoped Topology Manifold

namespace FlowAnalysis.Periodization

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Lattice := ℤ × ℤ

def shift (L : ℝ) (n : Lattice) : Plane := (L * (n.1 : ℝ), L * (n.2 : ℝ))

@[simp] theorem shift_zero (L : ℝ) : shift L 0 = 0 := by ext <;> simp [shift]

theorem shift_add (L : ℝ) (m n : Lattice) :
    shift L (m + n) = shift L m + shift L n := by
  ext <;> simp [shift, mul_add]

theorem finite_bounded_shifts {L : ℝ} (hL : 0 < L) (B : ℝ) :
    {n : Lattice | ‖shift L n‖ ≤ B}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (B / L)
  have hBN : B < L * (N : ℝ) := by
    have := (div_lt_iff₀ hL).mp hN
    nlinarith
  apply (Set.finite_Icc ((-(N : ℤ)), (-(N : ℤ))) ((N : ℤ), (N : ℤ))).subset
  intro n hn
  have h₁ : |(n.1 : ℝ)| < (N : ℝ) := by
    have h := (norm_fst_le (shift L n)).trans hn
    change |L * (n.1 : ℝ)| ≤ B at h
    rw [abs_mul, abs_of_pos hL] at h
    nlinarith
  have h₂ : |(n.2 : ℝ)| < (N : ℝ) := by
    have h := (norm_snd_le (shift L n)).trans hn
    change |L * (n.2 : ℝ)| ≤ B at h
    rw [abs_mul, abs_of_pos hL] at h
    nlinarith
  have h₁' := abs_lt.mp h₁
  have h₂' := abs_lt.mp h₂
  change ((-(N : ℤ)) ≤ n.1 ∧ (-(N : ℤ)) ≤ n.2) ∧
    (n.1 ≤ (N : ℤ) ∧ n.2 ≤ (N : ℤ))
  constructor <;> constructor
  · exact_mod_cast h₁'.1.le
  · exact_mod_cast h₂'.1.le
  · exact_mod_cast h₁'.2.le
  · exact_mod_cast h₂'.2.le

theorem norm_shift_le_of_support {L A B : ℝ} {f : Plane → ℝ}
    (hs : ∀ p, f p ≠ 0 → ‖p‖ ≤ B) {p : Plane} (hp : ‖p‖ ≤ A)
    {n : Lattice} (hn : f (p + shift L n) ≠ 0) : ‖shift L n‖ ≤ B + A := by
  calc
    ‖shift L n‖ = ‖(p + shift L n) - p‖ := by congr 1; abel
    _ ≤ ‖p + shift L n‖ + ‖p‖ := norm_sub_le _ _
    _ ≤ B + A := add_le_add (hs _ hn) hp

theorem exists_support_bound {f : Plane → ℝ} (hc : HasCompactSupport f) :
    ∃ B : ℝ, ∀ p, f p ≠ 0 → ‖p‖ ≤ B := by
  obtain ⟨B, hB⟩ := hc.isBounded.subset_closedBall (0 : Plane)
  exact ⟨B, fun p hp => by simpa using hB (subset_tsupport f hp)⟩

theorem locallyFinite_translates {L : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hc : HasCompactSupport f) :
    LocallyFinite (fun n : Lattice => Function.support (fun p => f (p + shift L n))) := by
  obtain ⟨B, hB⟩ := exists_support_bound hc
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), ?_⟩
  apply (finite_bounded_shifts hL (B + (‖x‖ + 1))).subset
  rintro n ⟨p, hp, hx⟩
  apply norm_shift_le_of_support hB (A := ‖x‖ + 1) _ hp
  have hn := norm_add_le (p - x) x
  rw [sub_add_cancel] at hn
  have hd : ‖p - x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  linarith

/-- The actual sum over the square lattice of period `L`. -/
def periodize (L : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ᶠ n : Lattice, f (x + shift L n)

theorem finite_support_periodization {L : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hc : HasCompactSupport f) (x : Plane) :
    (Function.support (fun n : Lattice => f (x + shift L n))).Finite :=
  (locallyFinite_translates hL hc).point_finite x

theorem periodize_shift (L : ℝ) (f : Plane → ℝ) (x : Plane) (m : Lattice) :
    periodize L f (x + shift L m) = periodize L f x := by
  unfold periodize
  calc
    _ = ∑ᶠ n : Lattice, f (x + shift L (n + m)) := by
      congr 1
      funext n
      rw [shift_add]
      congr 1
      abel
    _ = _ := finsum_comp_equiv (Equiv.addRight m) (f := fun n => f (x + shift L n))

theorem contDiff_periodize {L : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (periodize L f) := by
  exact (contMDiff_finsum (fun n : Lattice =>
    (hf.comp (contDiff_id.add contDiff_const)).contMDiff)
      (locallyFinite_translates hL hc)).contDiff

/-- Derivatives of an actual locally finite sum are actual sums of derivatives. -/
theorem fderiv_finsum_apply {ι : Type*} (F : ι → Plane → ℝ)
    (hF : ∀ i, Differentiable ℝ (F i))
    (hloc : LocallyFinite (fun i => Function.support (F i))) (x v : Plane) :
    fderiv ℝ (fun p => ∑ᶠ i, F i p) x v = ∑ᶠ i, fderiv ℝ (F i) x v := by
  classical
  obtain ⟨U, hU, hfin⟩ := hloc.closure x
  let S := hfin.toFinset
  have heq : (fun p => ∑ᶠ i, F i p) =ᶠ[𝓝 x] (fun p => ∑ i ∈ S, F i p) := by
    filter_upwards [hU] with p hp
    apply finsum_eq_sum_of_support_subset
    intro i hi
    exact hfin.mem_toFinset.mpr ⟨p, subset_tsupport (F i) hi, hp⟩
  have hdsub : Function.support (fun i => fderiv ℝ (F i) x v) ⊆ (S : Set ι) := by
    intro i hi
    by_contra hn
    have hx : x ∉ tsupport (F i) := by
      intro hx
      exact hn (hfin.mem_toFinset.mpr ⟨x, hx, mem_of_mem_nhds hU⟩)
    exact hi (by
      change (fderiv ℝ (F i) x) v = 0
      rw [fderiv_of_notMem_tsupport ℝ hx]
      rfl)
  rw [heq.fderiv_eq, fderiv_fun_sum (fun i _ => hF i x),
    finsum_eq_sum_of_support_subset _ hdsub]
  simp

theorem fderiv_periodize_apply {L : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x v : Plane) :
    fderiv ℝ (periodize L f) x v =
      periodize L (fun p => fderiv ℝ f p v) x := by
  change (fderiv ℝ (fun p => ∑ᶠ n : Lattice, f (p + shift L n)) x) v =
    ∑ᶠ n : Lattice, (fderiv ℝ f (x + shift L n)) v
  rw [fderiv_finsum_apply
    (fun n p => f (p + shift L n))
    (fun n => (hf.differentiable (by simp)).comp (differentiable_id.add_const _))
    (locallyFinite_translates hL hc)]
  simp only [fderiv_comp_add_right]

theorem directionalWord_periodize {L : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (vs : List Plane) :
    Concentration.directionalWord vs (periodize L f) =
      periodize L (Concentration.directionalWord vs f) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    simp only [Concentration.directionalWord]
    have hd : (fun x => fderiv ℝ (periodize L f) x v) =
        periodize L (fun x => fderiv ℝ f x v) :=
      funext (fun x => fderiv_periodize_apply hL hc hf x v)
    rw [hd]
    exact ih (hc.fderiv_apply ℝ v)
      ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right (by simp)))

theorem shift_index_zero_of_norm_lt {L : ℝ} (hL : 0 < L) (n : Lattice)
    (hn : ‖shift L n‖ < L) : n = 0 := by
  have h₁ : |(n.1 : ℝ)| < 1 := by
    have h := (norm_fst_le (shift L n)).trans_lt hn
    change |L * (n.1 : ℝ)| < L at h
    rw [abs_mul, abs_of_pos hL] at h
    nlinarith
  have h₂ : |(n.2 : ℝ)| < 1 := by
    have h := (norm_snd_le (shift L n)).trans_lt hn
    change |L * (n.2 : ℝ)| < L at h
    rw [abs_mul, abs_of_pos hL] at h
    nlinarith
  have h₁' : -(1 : ℤ) < n.1 ∧ n.1 < 1 := by exact_mod_cast abs_lt.mp h₁
  have h₂' : -(1 : ℤ) < n.2 ∧ n.2 < 1 := by exact_mod_cast abs_lt.mp h₂
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega

/-- Inside an explicit margin, no nonzero lattice translate contributes. -/
theorem periodize_eq_of_support_margin {L B : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hs : ∀ p, f p ≠ 0 → ‖p‖ ≤ B) (x : Plane) (hx : B + ‖x‖ < L) :
    periodize L f x = f x := by
  unfold periodize
  rw [finsum_eq_single (fun n : Lattice => f (x + shift L n)) (0 : Lattice)]
  · simp
  · intro n hn
    by_contra h
    exact hn (shift_index_zero_of_norm_lt hL n
      ((norm_shift_le_of_support hs le_rfl h).trans_lt hx))

/-- A closed fundamental square; its boundary has no effect on the later
Lebesgue integrals. -/
def cell (L : ℝ) : Set Plane := Icc (0 : Plane) (L, L)

theorem isCompact_cell (L : ℝ) : IsCompact (cell L) := isCompact_Icc

def representative (L : ℝ) (x : Plane) : Plane :=
  x - shift L (⌊x.1 / L⌋, ⌊x.2 / L⌋)

theorem representative_mem_cell {L : ℝ} (hL : 0 < L) (x : Plane) :
    representative L x ∈ cell L := by
  have h₁ := Int.sub_floor_div_mul_nonneg x.1 hL
  have h₂ := Int.sub_floor_div_mul_nonneg x.2 hL
  have h₃ := (Int.sub_floor_div_mul_lt x.1 hL).le
  have h₄ := (Int.sub_floor_div_mul_lt x.2 hL).le
  exact ⟨⟨by simpa [representative, shift, mul_comm] using h₁,
    by simpa [representative, shift, mul_comm] using h₂⟩,
    ⟨by simpa [representative, shift, mul_comm] using h₃,
    by simpa [representative, shift, mul_comm] using h₄⟩⟩

theorem norm_le_of_mem_cell {L : ℝ} {x : Plane} (hx : x ∈ cell L) : ‖x‖ ≤ L := by
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨by rw [abs_of_nonneg hx.1.1]; exact hx.2.1,
    by rw [abs_of_nonneg hx.1.2]; exact hx.2.2⟩

theorem periodize_eq_representative (L : ℝ) (f : Plane → ℝ) (x : Plane) :
    periodize L f x = periodize L f (representative L x) := by
  have h := periodize_shift L f (representative L x) (⌊x.1 / L⌋, ⌊x.2 / L⌋)
  simpa only [representative, sub_add_cancel] using h

/-- One concrete finite set suffices for all translated evaluations on a
bounded set, provided the functions share the stated support bound. -/
def activeIndices {L : ℝ} (hL : 0 < L) (B A : ℝ) : Finset Lattice :=
  (finite_bounded_shifts hL (B + A)).toFinset

theorem periodize_eq_sum_of_support_bound {L B A : ℝ} (hL : 0 < L)
    {f : Plane → ℝ} (hs : ∀ p, f p ≠ 0 → ‖p‖ ≤ B)
    {x : Plane} (hx : ‖x‖ ≤ A) :
    periodize L f x = ∑ n ∈ activeIndices hL B A, f (x + shift L n) := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  exact (finite_bounded_shifts hL (B + A)).mem_toFinset.mpr
    (norm_shift_le_of_support hs hx hn)

theorem norm_periodize_sub_le {L B δ : ℝ} (hL : 0 < L)
    {f g : Plane → ℝ} (hf : ∀ p, f p ≠ 0 → ‖p‖ ≤ B)
    (hg : ∀ p, g p ≠ 0 → ‖p‖ ≤ B)
    (hδ : ∀ p, ‖f p - g p‖ ≤ δ) (x : Plane) :
    ‖periodize L f x - periodize L g x‖ ≤
      ((activeIndices hL B L).card : ℝ) * δ := by
  classical
  have hx := norm_le_of_mem_cell (representative_mem_cell hL x)
  rw [periodize_eq_representative L f x, periodize_eq_representative L g x,
    periodize_eq_sum_of_support_bound hL hf hx,
    periodize_eq_sum_of_support_bound hL hg hx, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ activeIndices hL B L,
        ‖f (representative L x + shift L n) - g (representative L x + shift L n)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ activeIndices hL B L, δ := Finset.sum_le_sum (fun _ _ => hδ _)
    _ = _ := by simp

/-- Uniform convergence with a common compact support bound survives actual
lattice periodization, uniformly over the entire plane. -/
theorem tendstoUniformly_periodize {L B : ℝ} (hL : 0 < L)
    {ι : Type*} {l : Filter ι} {F : ι → Plane → ℝ} {f : Plane → ℝ}
    (hF : ∀ i p, F i p ≠ 0 → ‖p‖ ≤ B)
    (hf : ∀ p, f p ≠ 0 → ‖p‖ ≤ B)
    (hlim : TendstoUniformly F f l) :
    TendstoUniformly (fun i => periodize L (F i)) (periodize L f) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let N : ℝ := (activeIndices hL B L).card
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let δ := ε / (N + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδeq : (N + 1) * δ = ε := by
    dsimp [δ]
    exact mul_div_cancel₀ ε (by linarith : N + 1 ≠ 0)
  have hNδ : N * δ < ε := by nlinarith
  filter_upwards [Metric.tendstoUniformly_iff.mp hlim δ hδ] with i hi x
  have hbound : ∀ p, ‖F i p - f p‖ ≤ δ := by
    intro p
    simpa only [dist_eq_norm, norm_sub_rev] using (hi p).le
  have hh := norm_periodize_sub_le hL (hF i) hf hbound x
  rw [dist_eq_norm, norm_sub_rev]
  exact hh.trans_lt hNδ

theorem tsupport_directionalWord_subset (f : Plane → ℝ) (vs : List Plane) :
    tsupport (Concentration.directionalWord vs f) ⊆ tsupport f := by
  induction vs generalizing f with
  | nil => exact Subset.rfl
  | cons v vs ih =>
    apply (ih (fun p => fderiv ℝ f p v)).trans
    apply closure_minimal _ (isClosed_tsupport f)
    intro p hp
    by_contra hn
    exact hp (by
      change (fderiv ℝ f p) v = 0
      rw [fderiv_of_notMem_tsupport ℝ hn]
      rfl)

theorem support_bound_directionalWord {B : ℝ} {f : Plane → ℝ}
    (hs : ∀ p, f p ≠ 0 → ‖p‖ ≤ B) (vs : List Plane) :
    ∀ p, Concentration.directionalWord vs f p ≠ 0 → ‖p‖ ≤ B := by
  have hc : tsupport f ⊆ {p | ‖p‖ ≤ B} :=
    closure_minimal (fun p hp => hs p hp) (isClosed_le continuous_norm continuous_const)
  intro p hp
  exact hc (tsupport_directionalWord_subset f vs (subset_tsupport _ hp))

theorem periodize_mul_const (L : ℝ) (f : Plane → ℝ) (c : ℝ) :
    periodize L (fun p => f p * c) = fun p => periodize L f p * c := by
  funext p
  exact (finsum_mul (fun n : Lattice => f (p + shift L n)) c).symm

@[simp] theorem periodize_zero (L : ℝ) : periodize L (fun _ => 0) = fun _ => 0 := by
  funext p
  simp [periodize]

theorem norm_periodize_le {L B C : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hs : ∀ p, f p ≠ 0 → ‖p‖ ≤ B) (hb : ∀ p, ‖f p‖ ≤ C) (x : Plane) :
    ‖periodize L f x‖ ≤ ((activeIndices hL B L).card : ℝ) * C := by
  have hzero : ∀ p : Plane, (0 : ℝ) ≠ 0 → ‖p‖ ≤ B := by simp
  simpa using norm_periodize_sub_le hL hs hzero (by simpa using hb) x

theorem hasCompactSupport_of_support_bound {B : ℝ} {f : Plane → ℝ}
    (hs : ∀ p, f p ≠ 0 → ‖p‖ ≤ B) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) B)
  intro p hp
  simpa using hs p hp

theorem periodize_add {L : ℝ} (hL : 0 < L) {f g : Plane → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    periodize L (fun p => f p + g p) = fun p => periodize L f p + periodize L g p := by
  funext p
  exact finsum_add_distrib (finite_support_periodization hL hf p)
    (finite_support_periodization hL hg p)

theorem periodize_smul_const (L : ℝ) (f : Plane → ℝ) (c : ℝ) :
    periodize L (fun p => c • f p) = fun p => c • periodize L f p := by
  simpa only [smul_eq_mul, mul_comm c] using periodize_mul_const L f c

theorem periodize_neg (L : ℝ) (f : Plane → ℝ) :
    periodize L (fun p => -f p) = fun p => -periodize L f p := by
  simpa using periodize_smul_const L f (-1)

theorem periodize_sub {L : ℝ} (hL : 0 < L) {f g : Plane → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    periodize L (fun p => f p - g p) = fun p => periodize L f p - periodize L g p := by
  have h : periodize L (fun p => f p + -g p) =
      fun p => periodize L f p + periodize L (fun p => -g p) p :=
    periodize_add hL hf hg.neg
  rw [periodize_neg] at h
  simpa only [sub_eq_add_neg] using h

theorem shift_sub (L : ℝ) (m n : Lattice) :
    shift L (m - n) = shift L m - shift L n := by
  ext <;> simp [shift, mul_sub]

/-- A support packet of diameter smaller than the period can meet at most
one translate of any point. This is the no-cross-terms mechanism. -/
theorem shifts_eq_of_norm_le {L B : ℝ} (hL : 0 < L) (hsmall : 2 * B < L)
    (x : Plane) {m n : Lattice} (hm : ‖x + shift L m‖ ≤ B)
    (hn : ‖x + shift L n‖ ≤ B) : m = n := by
  apply sub_eq_zero.mp
  apply shift_index_zero_of_norm_lt hL
  calc
    ‖shift L (m - n)‖ = ‖(x + shift L m) - (x + shift L n)‖ := by
      rw [shift_sub]
      congr 1
      abel
    _ ≤ ‖x + shift L m‖ + ‖x + shift L n‖ := norm_sub_le _ _
    _ ≤ 2 * B := by linarith
    _ < L := hsmall

/-- On a common sufficiently small support packet, the actual lattice
periodization preserves products. Cross terms are excluded by the proved
uniqueness of a contributing translate. -/
theorem periodize_mul {L B : ℝ} (hL : 0 < L) (hsmall : 2 * B < L)
    {f g : Plane → ℝ} (hf : ∀ p, f p ≠ 0 → ‖p‖ ≤ B)
    (hg : ∀ p, g p ≠ 0 → ‖p‖ ≤ B) :
    periodize L (fun p => f p * g p) = fun p => periodize L f p * periodize L g p := by
  funext x
  classical
  by_cases hex : ∃ n : Lattice, f (x + shift L n) ≠ 0
  · obtain ⟨n, hn⟩ := hex
    have hfzero : ∀ m : Lattice, m ≠ n → f (x + shift L m) = 0 := by
      intro m hmn
      by_contra hm
      exact hmn (shifts_eq_of_norm_le hL hsmall x (hf _ hm) (hf _ hn))
    have hgzero : ∀ m : Lattice, m ≠ n → g (x + shift L m) = 0 := by
      intro m hmn
      by_contra hm
      exact hmn (shifts_eq_of_norm_le hL hsmall x (hg _ hm) (hf _ hn))
    unfold periodize
    rw [finsum_eq_single (fun m : Lattice => f (x + shift L m) * g (x + shift L m)) n
      (fun m hm => by
        change f (x + shift L m) * g (x + shift L m) = 0
        rw [hfzero m hm, zero_mul]),
      finsum_eq_single (fun m : Lattice => f (x + shift L m)) n hfzero,
      finsum_eq_single (fun m : Lattice => g (x + shift L m)) n hgzero]
  · have hfzero : ∀ n : Lattice, f (x + shift L n) = 0 := by simpa using hex
    simp [periodize, hfzero]

end
end FlowAnalysis.Periodization
