module
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Selecting one persistent class of weights on an open band -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket
open Set Filter
open scoped ContDiff Topology

/-- A real multiplier for a single elementary Hamiltonian. -/
structure Slow (U : Set ℝ) where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  compact : HasCompactSupport toFun
  inside : tsupport toFun ⊆ U

variable {U K : Set ℝ}

instance : CoeFun (Slow U) (fun _ => ℝ → ℝ) := ⟨Slow.toFun⟩

/-- A plateau containing an open neighbourhood of the prescribed compact set. -/
theorem slow_cutoff (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ χ : Slow U, (∀ t ∈ K, ∀ᶠ u in 𝓝 t, χ u = 1) ∧ ∀ t, χ t ∈ Icc 0 1 := by
  obtain ⟨V,ho,hv,hc,hvk⟩ := exists_open_between_and_isCompact_closure hk hu hs
  obtain ⟨W,hw,hs',hc',hwk⟩ := exists_open_between_and_isCompact_closure hvk hu hc
  obtain ⟨χ,hχ,hr,ht,he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hw hvk.isClosed hs'
  have h : tsupport χ = closure W := congrArg closure ht
  have hcomp : HasCompactSupport χ := show IsCompact (tsupport χ) from h.symm ▸ hwk
  refine ⟨⟨χ,hχ,hcomp,h.trans_subset hc'⟩,?_,fun t => hr (mem_range_self t)⟩
  intro t hK
  filter_upwards [ho.mem_nhds (hv hK)] with u hu'
  exact (he u).mp (subset_closure hu')

/-- The common cutoff is the only factor needed to extend local smoothness. -/
def Slow.localize (χ : Slow U) (hu : IsOpen U) (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    Slow U where
  toFun t := χ t * f t
  smooth := by
    refine contDiff_iff_contDiffAt.mpr fun t => ?_
    by_cases ht : t ∈ U
    · exact χ.smooth.contDiffAt.mul (hf.contDiffAt (hu.mem_nhds ht))
    · have hn : t ∉ tsupport (fun u => χ u * f u) :=
        fun h => ht (χ.inside (tsupport_mul_subset_left h))
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hn)
  compact := χ.compact.mul_right
  inside := tsupport_mul_subset_left.trans χ.inside

variable {J : Type} {w : J → ℝ → ℝ}

/-- Index the factors by branches, so repeated off-class weights are retained. -/
def offClass [Fintype J] (U : Set ℝ) (w : J → ℝ → ℝ) (i₀ : J) : Finset J := by
  classical
  exact Finset.univ.filter (fun i => ¬ EqOn (w i) (w i₀) U)

theorem mem_offClass [Fintype J] {i₀ i : J} :
    i ∈ offClass U w i₀ ↔ ¬ EqOn (w i) (w i₀) U := by
  classical
  simp [offClass]

theorem offClass_card [Fintype J] (U : Set ℝ) (w : J → ℝ → ℝ) (i₀ : J) :
    (offClass U w i₀).card < Fintype.card J := by
  apply Finset.card_lt_card (t := Finset.univ)
  refine ⟨Finset.subset_univ _, fun h => ?_⟩
  exact mem_offClass.mp (h (Finset.mem_univ i₀)) (fun _ _ => rfl)

def selector (w : J → ℝ → ℝ) (i₀ : J) (S : Finset J) (χ : ℝ → ℝ) (t z : ℝ) :=
  χ t * (z / w i₀ t)^2 * ∏ i ∈ S, (z - w i t) / (w i₀ t - w i t)

theorem selector_zero (w : J → ℝ → ℝ) (i₀ : J) (S : Finset J) (χ : ℝ → ℝ) (t : ℝ) :
    selector w i₀ S χ t 0 = 0 := by simp [selector]

def denominator (w : J → ℝ → ℝ) (i₀ : J) (S : Finset J) (t : ℝ) :=
  w i₀ t ^ 2 * ∏ i ∈ S, (w i₀ t - w i t)

/-- Choosing the linear part in exactly r factors gives the coefficient
of degree r+2, before application of the cutoff. -/
def rawCoeff (w : J → ℝ → ℝ) (i₀ : J) (S : Finset J) (r : ℕ) (t : ℝ) : ℝ := by
  classical
  exact (∑ L ∈ S.powerset with L.card = r, ∏ i ∈ S \ L, -w i t) * (denominator w i₀ S t)⁻¹

theorem rawCoeff_smooth (i₀ : J) (S : Finset J) (r : ℕ)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ U, w i₀ t ≠ 0)
    (hne : ∀ i ∈ S, ∀ t ∈ U, w i t ≠ w i₀ t) :
    ContDiffOn ℝ ∞ (rawCoeff w i₀ S r) U := by
  classical
  have hd : ContDiffOn ℝ ∞ (denominator w i₀ S) U :=
    ((hw i₀).pow 2).mul (contDiffOn_prod (f := fun i t => w i₀ t - w i t)
      (fun i _ => (hw i₀).sub (hw i)))
  have hnd : ∀ t ∈ U, denominator w i₀ S t ≠ 0 := fun t ht =>
    mul_ne_zero (pow_ne_zero 2 (hn t ht))
      (Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hne i hi t ht).symm)
  exact (ContDiffOn.sum (f := fun L t => ∏ i ∈ S \ L, -w i t)
    (s := S.powerset.filter fun L => L.card = r) (fun L _ =>
      contDiffOn_prod (f := fun i t => -w i t) (fun i _ => (hw i).neg))).mul (hd.inv hnd)

/-- A power expansion with a specified upper limit. This identity also
holds off the band, where the real division convention is used. -/
theorem selector_expansion (w : J → ℝ → ℝ) (i₀ : J) (S : Finset J) {k : ℕ}
    (hk : S.card < k) (χ : ℝ → ℝ) (t z : ℝ) :
    (∑ r ∈ Finset.range k, χ t * rawCoeff w i₀ S r t * z^(r+2)) =
      selector w i₀ S χ t z := by
  classical
  have hm : ∀ L ∈ S.powerset, L.card ∈ Finset.range k := fun _ h =>
    Finset.mem_range.mpr ((Finset.card_le_card (Finset.mem_powerset.mp h)).trans_lt hk)
  calc
    _ = ∑ L ∈ S.powerset, χ t * ((∏ i ∈ S \ L, -w i t) *
          (denominator w i₀ S t)⁻¹) * z^(L.card+2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [rawCoeff, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.mp hL).2]
    _ = _ := by
      rw [selector, Finset.prod_div_distrib]
      simp only [sub_eq_add_neg]
      rw [Finset.prod_add (fun _ => z) (fun i => -w i t)]
      simp only [Finset.prod_const, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [denominator, sub_eq_add_neg, mul_inv_rev, pow_add]
      ring

variable [Fintype J]

theorem offClass_ne (i₀ : J)
    (he : ∀ i, EqOn (w i) (w i₀) U ∨ ∀ t ∈ U, w i t ≠ w i₀ t) :
    ∀ i ∈ offClass U w i₀, ∀ t ∈ U, w i t ≠ w i₀ t :=
  fun i hi => (he i).resolve_left (mem_offClass.mp hi)

theorem selector_eval (i₀ : J) (χ : Slow U) (hn : ∀ t ∈ U, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) U ∨ ∀ t ∈ U, w i t ≠ w i₀ t)
    (i : J) (t : ℝ) :
    selector w i₀ (offClass U w i₀) χ t (w i t) =
      if w i t = w i₀ t then χ t else 0 := by
  by_cases ht : t ∈ U
  · by_cases h : w i t = w i₀ t
    · have hp : (∏ j ∈ offClass U w i₀, (w i₀ t - w j t) / (w i₀ t - w j t)) = 1 :=
        Finset.prod_eq_one fun j hj =>
          div_self (sub_ne_zero.mpr (offClass_ne i₀ he j hj t ht).symm)
      rw [ite_eq_left h, selector, h, div_self (hn t ht), hp]
      simp
    · have hi : i ∈ offClass U w i₀ := mem_offClass.mpr fun hf => h (hf ht)
      rw [ite_eq_right h, selector, Finset.prod_eq_zero hi (by simp), mul_zero]
  · have hz : χ t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (χ.inside h))
    simp [selector,hz]

/-- Both plateaus may be fixed before the choice of Fourier frequencies.
The outer one works for every coefficient and every bracket length. -/
theorem smooth_selector_neighbourhood (i₀ : J) (hu : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ U, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) U ∨ ∀ t ∈ U, w i t ≠ w i₀ t) :
    ∃ (χ ρ : Slow U) (a : ℕ → Slow U), (∀ t ∈ K, ∀ᶠ u in 𝓝 t, χ u = 1) ∧
      (∀ t, χ t ∈ Icc 0 1) ∧ (∀ r, ∀ t ∈ tsupport (a r), ∀ᶠ u in 𝓝 t, ρ u = 1) ∧
      (∀ t z, (∑ r ∈ Finset.range (Fintype.card J), a r t * z^(r+2)) =
        selector w i₀ (offClass U w i₀) χ t z) ∧
      ∀ i t, (∑ r ∈ Finset.range (Fintype.card J), a r t * w i t ^ (r+2)) =
        if w i t = w i₀ t then χ t else 0 := by
  obtain ⟨χ,hχ,hr⟩ := slow_cutoff hu hk hs
  obtain ⟨ρ,hρ,_⟩ := slow_cutoff hu χ.compact.isCompact χ.inside
  let S := offClass U w i₀
  let a := fun r => χ.localize hu (rawCoeff w i₀ S r)
    (rawCoeff_smooth i₀ S r hw hn (offClass_ne i₀ he))
  have hpoly : ∀ t z, (∑ r ∈ Finset.range (Fintype.card J), a r t * z^(r+2)) =
      selector w i₀ S χ t z :=
    selector_expansion w i₀ S (offClass_card U w i₀) χ
  refine ⟨χ,ρ,a,hχ,hr,?_,hpoly,?_⟩
  · intro r t ht
    exact hρ t (tsupport_mul_subset_left (f := χ) (g := rawCoeff w i₀ S r) ht)
  · intro i t
    rw [hpoly]
    exact selector_eval i₀ χ hn he i t

theorem smooth_selector (i₀ : J) (hu : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ U, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) U ∨ ∀ t ∈ U, w i t ≠ w i₀ t) :
    ∃ (χ ρ : Slow U) (a : ℕ → Slow U), (∀ t ∈ K, χ t = 1) ∧
      (∀ t, χ t ∈ Icc 0 1) ∧ (∀ r, ∀ t ∈ tsupport (a r), ρ t = 1) ∧
      ∀ i t, (∑ r ∈ Finset.range (Fintype.card J), a r t * w i t ^ (r+2)) =
        if w i t = w i₀ t then χ t else 0 := by
  obtain ⟨χ,ρ,a,hχ,hr,hρ,_,ha⟩ := smooth_selector_neighbourhood i₀ hu hk hs hw hn he
  exact ⟨χ,ρ,a,fun t ht => (hχ t ht).self_of_nhds,hr,
    fun r t ht => (hρ r t ht).self_of_nhds,ha⟩

end SingleControl.WavePacket
