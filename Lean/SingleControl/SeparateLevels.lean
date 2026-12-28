module
public import SingleControl.Branch
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Localized nonnegative coefficients on a regular height interval -/
@[expose] public noncomputable section
namespace SingleControl.Separate
open Set Filter Metric Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {I : Set ℝ} {s x : ℝ}

/-- The coefficient is supported in height space. The physical packet
trace is obtained after pullback and multiplication by the speed. -/
structure Level (I : Set ℝ) where
  q : ℝ → ℝ
  smooth : ContDiff ℝ ∞ q
  nonneg : ∀ x, 0 ≤ q x
  compact : HasCompactSupport q
  localizes : tsupport q ⊆ I

namespace Level

def signal (q : Level I) (p : Densities c) (s : ℝ) := p.u s * q.q (p.u s)
def data (q : Level I) (p : Densities c) (s : ℝ) := p.u s ^ 3 * q.q (p.u s)

theorem weighted (q : Level I) (p : Densities c) (s : ℝ) :
    q.data p s = p.u s ^ 2 * q.signal p s := by
  unfold signal data
  ring

theorem signal_smooth (q : Level I) (p : Densities c) : ContDiff ℝ ∞ (q.signal p) :=
  p.smooth_u.mul (q.smooth.comp p.smooth_u)

theorem data_smooth (q : Level I) (p : Densities c) : ContDiff ℝ ∞ (q.data p) :=
  (p.smooth_u.pow 3).mul (q.smooth.comp p.smooth_u)

theorem signal_support (q : Level I) (p : Densities c) :
    tsupport (q.signal p) ⊆ p.u ⁻¹' I :=
  (tsupport_mul_subset_right (f := p.u) (g := q.q ∘ p.u)).trans
    ((tsupport_comp_subset_preimage q.q p.smooth_u.continuous).trans
      (preimage_mono q.localizes))

theorem signal_inlet (q : Level I) (p : Densities c) (hi : I ⊆ Ioi 0) :
    tsupport (q.signal p) ⊆ Ioo 0 c.L := by
  intro y hy
  exact positive_preimage p (hi (q.signal_support p hy)) rfl

theorem signal_compact (q : Level I) (p : Densities c) : HasCompactSupport (q.signal p) :=
  HasCompactSupport.of_support_subset_isCompact (K := Icc 0 c.L) isCompact_Icc
    (fun y hy => Ioo_subset_Icc_self (by_contra fun h =>
      hy (by simp [signal,p.in_off y h])))

theorem data_nonneg (q : Level I) (p : Densities c) (y : ℝ) : 0 ≤ q.data p y :=
  mul_nonneg (pow_nonneg (inlet_nonneg p y) _) (q.nonneg _)

theorem vanish (q : Level I) (hx : x ∉ I) : q.q x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (q.localizes h)

theorem bump (hx : I ∈ 𝓝 x) :
    ∃ b : ContDiffBump x, tsupport b ⊆ I := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp hx
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  exact ⟨b,by rw [b.tsupport_eq]; exact h⟩

/-- The square permits either slope while keeping the coefficient nonnegative. -/
theorem prescribe (hx : I ∈ 𝓝 x) (v : ℝ) :
    ∃ q : Level I, q.q x = 1 ∧ HasDerivAt q.q v x := by
  obtain ⟨b,hb⟩ := bump hx
  let f := fun y : ℝ => (1 + (v/2) * (y-x)) ^ 2
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2
  let q : Level I := ⟨fun y => b y * f y,b.contDiff.mul hf,
    fun _ => mul_nonneg b.nonneg (sq_nonneg _), b.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans hb⟩
  have he : q.q =ᶠ[𝓝 x] f := by
    filter_upwards [b.eventuallyEq_one] with y hy
    exact show b y * f y = f y by rw [show b y = 1 from hy,one_mul]
  refine ⟨q,he.eq_of_nhds.trans (by simp [f]),?_⟩
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hd := ((((hasDerivAt_id' x).sub_const x).const_mul (v/2)).const_add 1).pow 2
  exact hd.congr_deriv (by norm_num; ring)

theorem slope (p : Densities c) (hs : s ∈ Ioo 0 c.L) (hr : deriv p.u s ≠ 0)
    (hi : I ∈ 𝓝 (p.u s)) : ∃ q : Level I, 0 < q.data p s ∧ deriv (q.data p) s = 1 := by
  have hu := p.in_pos s hs
  let v := ((deriv p.u s)⁻¹ - 3 * p.u s ^ 2) / (p.u s ^ 3)
  obtain ⟨q,hq,hv⟩ := prescribe hi v
  have hd := (p.smooth_u.differentiable (by simp) s).hasDerivAt
  refine ⟨q,by rw [data,hq,mul_one]; exact pow_pos hu _,?_⟩
  have h : HasDerivAt (q.data p) _ s := (hd.pow 3).mul (hv.comp s hd)
  rw [h.deriv]
  simp only [hq,Pi.pow_apply,mul_one,v]
  norm_num
  field_simp [hu.ne',hr]
  ring

/-- A gap in height separates the two supports on every inverse branch. -/
theorem pair (p : Densities c) (hs : s ∈ Ioo 0 c.L) (hr : deriv p.u s ≠ 0)
    (hi : I ∈ 𝓝 (p.u s)) :
    ∃ q r : Level I, 0 < q.data p s ∧ deriv (q.data p) s = 1 ∧
      (∃ y ∈ Ioo 0 c.L, 0 < r.data p y) ∧ r.data p =ᶠ[𝓝 s] 0 ∧
      Disjoint (tsupport q.q) (tsupport r.q) := by
  obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hi (lt_mem_nhds (p.in_pos s hs)))
  obtain ⟨m,hm,hm'⟩ := exists_between hl
  obtain ⟨t,ht,ht'⟩ := exists_between hm
  have ht₀ : 0 < t := (hsub (show t ∈ Ioo l u from ⟨ht,ht'.trans (hm'.trans hu)⟩)).2
  have h₀ : p.u 0 = 0 := p.in_off 0 (by simp)
  obtain ⟨y,_,hy⟩ := intermediate_value_Icc hs.1.le p.smooth_u.continuous.continuousOn
    (show t ∈ Icc (p.u 0) (p.u s) from ⟨by rw [h₀]; exact ht₀.le,(ht'.trans hm').le⟩)
  obtain ⟨q,hq,hd⟩ := slope p hs hr (isOpen_Ioo.mem_nhds (show p.u s ∈ Ioo m u from ⟨hm',hu⟩))
  obtain ⟨r,hr₁,_⟩ := prescribe (isOpen_Ioo.mem_nhds (show t ∈ Ioo l m from ⟨ht,ht'⟩)) 0
  have hqI : Ioo m u ⊆ I := fun _ h => (hsub ⟨hm.trans h.1,h.2⟩).1
  have hrI : Ioo l m ⊆ I := fun _ h => (hsub ⟨h.1,h.2.trans (hm'.trans hu)⟩).1
  let Q : Level I := { q with localizes := q.localizes.trans hqI }
  let R : Level I := { r with localizes := r.localizes.trans hrI }
  refine ⟨Q,R,hq,hd,⟨y,positive_preimage p ht₀ hy,?_⟩,?_,?_⟩
  · change 0 < p.u y ^ 3 * r.q (p.u y)
    rw [hy,hr₁,mul_one]
    exact pow_pos ht₀ _
  · filter_upwards [p.smooth_u.continuous.continuousAt.eventually (lt_mem_nhds hm')] with z hz
    change p.u z ^ 3 * r.q (p.u z) = 0
    rw [r.vanish (fun h => hz.not_ge h.2.le),mul_zero]
  · exact disjoint_left.mpr fun _ ha hb => (q.localizes ha).1.not_ge (r.localizes hb).2.le

end Level
end SingleControl.Separate
