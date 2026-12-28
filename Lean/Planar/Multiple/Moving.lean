module

public import Planar.Multiple.Universal
public import Planar.InteriorProof.ShortSteps

/-! # Moving time windows in the availability condition -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open Passage
open Seed (Advance)
variable {a b : ℕ → ℝ} {v u : C(K,X Ω)} {Y Z : ℕ → C(K,X Ω)} {z : X Ω}

structure Windows (T : ℝ) (a b : ℕ → ℝ) : Prop where
  left : ∀ j, 0 ≤ a j
  right : ∀ j, b j ≤ T
  apart : ∀ j, a j < b j
  short : Tendsto (fun j => b j - a j) atTop (𝓝 0)

def timeFactor (D : Data Ω) := 2 * ‖D.2.2.1‖ + 1

def price (ν : ℝ) (D : Data Ω) (d e i : ℝ) : ℝ :=
  Real.exp (2*(d*timeFactor D)) * (i^2 + (d*‖drift ν D‖^2 + (1/ν)*e))

theorem price_bound (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ T) (q : TestSpace Ω)
    {x y : X Ω} (h : Advance ν F l r x y)
    (hs : (r-l) * timeFactor (pack dom q) ≤ 1/2) :
    dist (curl Ω y) q.val ^ 2 ≤ price ν (pack dom q) (r-l) (∫ s in l..r, ‖F s‖^2)
      (dist (curl Ω x) q.val) := by
  let D := pack dom q
  obtain ⟨sol,hend⟩ := h
  have hw := free_leg dom hν zero_lt_one (sub_pos.mpr hlr) (shift_force hl hlr.le hr hf)
    (by unfold timeFactor; positivity : 0 ≤ timeFactor D) (by rwa [div_one])
    (Q := fun _ => D) (r := fun _ => 0) continuous_const continuous_const
    (fun t => hasDerivAt_const t _) (fun _ _ => pack_valid dom q)
    (by intro t _; rw [one_smul]; exact le_rfl)
    (c := ‖drift ν D‖) (by intro t _; rw [one_smul,sub_zero]) sol hend
  rw [intervalIntegral.integral_comp_add_left (fun s => ‖F s‖^2) l,add_zero,add_sub_cancel,
    div_one,div_one] at hw
  exact hw

variable [CompactSpace K]

theorem uniform_price (dom : Domain Ω Γ) (ν : ℝ) (v : C(K,X Ω))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p : ℝ × ℝ × C(K,X Ω) in 𝓝 (0,0,v), ∀ k ∈ (univ : Set K),
      ∃ q : TestSpace Ω, dist (curl Ω (v k)) q.val < r ∧
        p.1 * timeFactor (pack dom q) ≤ 1/2 ∧
        price ν (pack dom q) p.1 p.2.1 (dist (curl Ω (p.2.2 k)) q.val) < r^2 := by
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro k _
  obtain ⟨q,hq⟩ := (testSpace_dense dom.isOpen).exists_dist_lt (curl Ω (v k)) hr
  change dist (curl Ω (v k)) q.val < r at hq
  let X' := ℝ × ℝ × C(K,X Ω)
  let p : X' × K := ((0,0,v),k)
  let D := pack dom q
  have hi : Continuous (fun x : X' × K => dist (curl Ω (v x.2)) q.val) :=
    ((curl Ω).continuous.comp (v.continuous.comp continuous_snd)).dist continuous_const
  have ha : Continuous (fun x : X' × K => x.1.1 * timeFactor D) :=
    continuous_fst.fst.mul continuous_const
  have he : Continuous (fun x : X' × K => x.1.2.2 x.2) :=
    continuous_eval.comp (continuous_fst.snd.snd.prodMk continuous_snd)
  have hc : Continuous (fun x : X' × K => price ν D x.1.1 x.1.2.1
      (dist (curl Ω (x.1.2.2 x.2)) q.val)) := by
    have hd := ((curl Ω).continuous.comp he).dist (continuous_const (y := q.val))
    exact (Real.continuous_exp.comp (continuous_const.mul ha)).mul
      ((hd.pow 2).add ((continuous_fst.fst.mul continuous_const).add
        (continuous_const.mul continuous_fst.snd.fst)))
  have hp : price ν D 0 0 (dist (curl Ω (v k)) q.val) < r^2 := by
    simpa [price] using (sq_lt_sq₀ dist_nonneg hr.le).mpr hq
  have ht : 0 * timeFactor D < 1/2 := by norm_num
  filter_upwards [(hi.continuousAt (x := p)).eventually (gt_mem_nhds hq),
    (ha.continuousAt (x := p)).eventually (gt_mem_nhds ht),
    (hc.continuousAt (x := p)).eventually (gt_mem_nhds hp)] with x hx ha hc
  exact ⟨q,hx,ha.le,hc⟩

end Planar.Interior.Multiple
