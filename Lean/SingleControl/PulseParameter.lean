module

public import SingleControl.PulseComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Parameter estimates for the half-line problem

For bounded parameters the value bound is independent of the initial
decay constant. Subtracting two cell equations then gives a local bound
for the difference quotients of the values and first moments.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology Real

theorem abs_barrier {u uz : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {D B C : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (ha : ∀ t ∈ Ioo (0:ℝ) 1, |a t| ≤ D)
    (hc : Continuous (Function.uncurry u))
    (hi : ∀ z : ℝ, 0 ≤ z → u 0 z = 0)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, |u t 0| ≤ B)
    (htail : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z → |u t z| ≤ C * exp (-z))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z → HasDerivAt (u t) (uz t z) z)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z →
      ∃ d e : ℝ, HasDerivAt (fun s => u s z) d t ∧ HasDerivAt (uz t) e z ∧
        |d - e - a t * uz t z| ≤ B * exp (-z))
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |u t z| ≤ B * exp (D+2) * exp (-z) := by
  have hle : B * exp ((D+2)*t-z) ≤ B * exp (D+2) * exp (-z) := by
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hB
    have hpos : 0 ≤ D+2 := by positivity
    exact exp_le_exp.mpr (by linarith [mul_le_of_le_one_right hpos ht.2])
  refine le_trans ?_ hle
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    apply barrier (u := fun s y => -u s y) (uz := fun s y => -uz s y) (C := C)
      hD hB ha hc.neg _ _ _ (fun s hs y hy => (hd s hs y hy).neg) _ ht hz
    · intro y hy
      rw [hi y hy,neg_zero]
    · exact fun s hs => (neg_le_abs _).trans (hw s hs)
    · exact fun s hs y hy => (neg_le_abs _).trans (htail s hs y hy)
    · intro s hs y hy
      obtain ⟨d,e,hd',he,h⟩ := hp s hs y hy
      refine ⟨_,_,hd'.neg,he.neg,?_⟩
      linarith [(neg_le_abs _).trans h]
  · apply barrier (C := C) hD hB ha hc (fun y hy => (hi y hy).le)
      (fun s hs => (le_abs_self _).trans (hw s hs))
      (fun s hs y hy => (le_abs_self _).trans (htail s hs y hy)) hd _ ht hz
    intro s hs y hy
    obtain ⟨d,e,hd',he,h⟩ := hp s hs y hy
    exact ⟨d,e,hd',he,(le_abs_self _).trans h⟩

namespace Cell
variable {b : ℝ → ℝ} {r s R B : ℝ}

/-- Uniform in r whenever |r| ≤ R. -/
theorem uniform_decay (c : Cell b r) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B) (hr : |r| ≤ R)
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |c.H t z| ≤ B * exp (R*B+2) * exp (-z) := by
  have hR := (abs_nonneg _).trans hr
  apply abs_barrier (a := fun t => r*b t) (C := c.C)
    (mul_nonneg hR hB) hB _ c.cont c.init _ (fun s hs y hy => (c.decay s hs y hy).1)
    (fun s hs => c.space s (Ioo_subset_Icc_self hs)) _ ht hz
  · intro s hs
    rw [abs_mul]
    exact mul_le_mul hr (hb s (Ioo_subset_Icc_self hs)) (abs_nonneg _) hR
  · intro s hs
    rw [c.wall s hs]
    exact hb s hs
  · intro s hs y hy
    refine ⟨_,_,c.time s hs y hy,c.pde s (Ioo_subset_Icc_self hs) y hy,?_⟩
    rw [sub_sub_cancel,sub_self,abs_zero]
    exact mul_nonneg hB (exp_pos _).le

/-- The constant uses the spatial derivative estimate at one base point r.
The result compares that cell with every cell at nearby s. -/
theorem parameter_bound (c : Cell b r) (d : Cell b s) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B) (hs : |s| ≤ R)
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |d.H t z - c.H t z| ≤ |s-r| * B * c.C * exp (R*B+2) * exp (-z) := by
  have hR := (abs_nonneg _).trans hs
  have hC := c.nonneg
  apply abs_barrier (u := fun u y => d.H u y - c.H u y)
    (uz := fun u y => d.Hz u y - c.Hz u y)
    (a := fun u => s*b u) (C := d.C+c.C) (mul_nonneg hR hB)
    (show 0 ≤ |s-r| * B * c.C by positivity) _ (d.cont.sub c.cont) _ _ _ _ _ ht hz
  · intro u hu
    rw [abs_mul]
    exact mul_le_mul hs (hb u (Ioo_subset_Icc_self hu)) (abs_nonneg _) hR
  · intro y hy
    rw [c.init y hy,d.init y hy,sub_zero]
  · intro u hu
    rw [c.wall u hu,d.wall u hu,sub_self,abs_zero]
    positivity
  · intro u hu y hy
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (d.decay u hu y hy).1 (c.decay u hu y hy).1)
  · intro u hu y hy
    have hu' := Ioo_subset_Icc_self hu
    exact (d.space u hu' y hy).sub (c.space u hu' y hy)
  · intro u hu y hy
    have hu' := Ioo_subset_Icc_self hu
    refine ⟨_,_,(d.time u hu y hy).sub (c.time u hu y hy),
      (d.pde u hu' y hy).sub (c.pde u hu' y hy),?_⟩
    have h : |(s-r)*b u*c.Hz u y| ≤ |s-r| * B * c.C * exp (-y) := by
      rw [abs_mul,abs_mul,mul_assoc (|s-r| * B)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _ hu') (abs_nonneg _))
        (c.decay u hu' y hy.le).2 (abs_nonneg _) (by positivity)
    convert h using 2
    ring

theorem value_continuous (f : ∀ r, Cell b r)
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    Continuous (fun r => (f r).H t z) := by
  rw [continuous_iff_continuousAt]
  intro r
  have hC := (f r).nonneg
  have hbound : ∀ u ∈ Icc (0:ℝ) 1, |b u| ≤ (f r).C := by
    intro u hu
    simpa [(f r).wall u hu] using ((f r).decay u hu 0 le_rfl).1
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s => |s-r| * (f r).C * (f r).C *
      exp ((|r|+1)*(f r).C + 2) * exp (-z)) (𝓝 r) (𝓝 0) := by
    have h₀ : Tendsto (fun s => |s-r|) (𝓝 r) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 r)).sub_const r).abs
    have h₁ := (h₀.mul_const (f r).C).mul_const (f r).C
    simpa using (h₁.mul_const (exp ((|r|+1)*(f r).C + 2))).mul_const (exp (-z))
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [(continuous_abs.continuousAt (x := r)).eventually
    (gt_mem_nhds (lt_add_one |r|))] with s hs
  exact (f r).parameter_bound (f s) hC hbound hs.le ht hz

theorem moment_continuous (f : ∀ r, Cell b r) (hb : Shape b) :
    Continuous (fun r => (f r).moment) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hb.smooth.continuous.continuousOn
  have hB₀ := (norm_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)
  rw [continuous_iff_continuousAt]
  intro r
  have he : IntegrableOn (fun z : ℝ => z * exp (-z)) (Ioi (0:ℝ)) := by
    simpa using (integrableOn_rpow_mul_exp_neg_rpow (s := (1:ℝ)) (p := (1:ℝ))
      (by norm_num) zero_lt_one)
  apply tendsto_integral_filter_of_dominated_convergence
      (F := fun s z => z * (f s).H 1 z)
      (f := fun z => z * (f r).H 1 z) (μ := volume.restrict (Ioi (0:ℝ)))
      (fun z => (B * exp ((|r|+1)*B+2)) * (z * exp (-z)))
  · exact Eventually.of_forall fun s => (f s).moment_integrable.aestronglyMeasurable
  · filter_upwards [(continuous_abs.continuousAt (x := r)).eventually
      (gt_mem_nhds (lt_add_one |r|))] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hz.out,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((f s).uniform_decay hB₀ hB hs.le
      ⟨zero_le_one,le_rfl⟩ hz.out.le) hz.out.le
  · exact he.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact ((value_continuous f ⟨zero_le_one,le_rfl⟩ hz.out.le).continuousAt.tendsto).const_mul z

end Cell
end SingleControl.Pulse
