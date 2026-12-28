module

public import SingleControl.PulseMesh
public import SingleControl.Endpoint
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Continuously parametrised one-profile trains

For fixed mesh and shapes, the signals depend jointly continuously on
all sampled weights together with all time derivatives. This gives
families of admissible physical wall inputs, including a background
motion. Their endpoints are continuous by the one-profile evolution result.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology LocalizedBoundary SingleControl.Wall
open scoped ContDiff

theorem Slot.derivative (p : Slot) (k : ℕ) (t : ℝ) :
    iteratedDeriv k p.signal t =
      p.A/p.r * (((p.r^2)⁻¹)^k * iteratedDeriv k p.shape (p.phase t)) := by
  have h : ContDiff ℝ k (fun z => p.shape (1+z)) :=
    (p.valid.smooth.of_le (by simp)).comp (contDiff_const.add contDiff_id)
  have hp (s : ℝ) : p.phase s = 1 + (p.r^2)⁻¹ * (s-p.stop) := by
    rw [phase,div_eq_inv_mul]
  unfold signal
  simp_rw [hp]
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const k (fun x => p.shape (1 + (p.r ^ 2)⁻¹ * x)) p.stop,
    iteratedDeriv_comp_const_mul h (p.r^2)⁻¹,iteratedDeriv_comp_const_add]

/-- Positive radii depend on the parameters through the samples of the weights.
The coefficient and shape list is common to the whole family. -/
structure Program (K : Type) [TopologicalSpace K] (m : ℕ) where
  base : ListData m
  g : K → Fin m → ℝ → ℝ
  bounded : ∀ p j t, g p j t ∈ Icc 0 base.G
  joint : ∀ j t, Continuous (fun p => g p j t)

namespace Program
variable {K : Type} [TopologicalSpace K] {m n : ℕ} (q : Program K m)
  {b x T ζ ζ' width h : ℝ} {a : K → ℝ → ℝ}

def data (p : K) : ListData m :=
  {q.base with rate := q.g p,weights := q.bounded p}

def signals (n : ℕ) (x h : ℝ) (hh : 0 < h) (p : K) :=
  train ((q.data p).slots (n := n) x h hh)

theorem slot_continuous (x : ℝ) (hh : 0 < h) (i : Fin n × Fin m) (k : ℕ) :
    Continuous (fun z : K × ℝ =>
      iteratedDeriv k ((q.data z.1).slots x h hh i).signal z.2) := by
  let r (z : K × ℝ) := ((q.data z.1).slots x h hh i).r
  have hr : Continuous r :=
    continuous_const.mul (((q.joint _ _).comp continuous_fst).add continuous_const)
  have hp (z : K × ℝ) : r z ≠ 0 := ((q.data z.1).slots x h hh i).pos.ne'
  have hphase : Continuous (fun z : K × ℝ => ((q.data z.1).slots x h hh i).phase z.2) :=
    continuous_const.add ((continuous_snd.sub continuous_const).div (hr.pow 2)
      (fun z => pow_ne_zero 2 (hp z)))
  simp only [Slot.derivative]
  exact (continuous_const.div hr hp).mul
    ((((hr.pow 2).inv₀ (fun z => pow_ne_zero 2 (hp z))).pow k).mul
      (((q.base.valid i.2).smooth.continuous_iteratedDeriv k (by simp)).comp hphase))

theorem signals_continuous (n : ℕ) (x : ℝ) (hh : 0 < h) (k : ℕ) :
    Continuous (fun z : K × ℝ => iteratedDeriv k (q.signals n x h hh z.1) z.2) := by
  apply (continuous_finsetSum Finset.univ
    (fun (i : Fin n × Fin m) _ => q.slot_continuous x hh i k)).congr
  intro z
  exact (iteratedDeriv_fun_sum (f := fun (i : Fin n × Fin m) => ((q.data z.1).slots x h hh i).signal)
    (x := z.2) (n := k) (I := Finset.univ) (fun i _ =>
      (((q.data z.1).slots x h hh i).smooth.of_le (by simp)).contDiffAt)).symm

/-- Terminal integral, uniform primitive tolerance, common compact support,
and continuity of every time derivative on one common sequence of meshes. -/
theorem family (ha : Family K T b ζ a) (hz : ζ < ζ') (hw : 0 < width)
    (hb : 0 ≤ b) (hstart : b < x) (hstop : x + width < T) :
    ∀ᶠ n : ℕ in atTop, ∃ hh : 0 < width / (n:ℝ),
      Family K T b ζ' (fun p => a p + q.signals n x (width / n) hh p) := by
  have ht : Tendsto (fun n : ℕ => width / n * q.base.coefficient) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop width).mul_const q.base.coefficient
  filter_upwards [eventually_gt_atTop 0,q.base.eventually_fine width,
    ht.eventually (gt_mem_nhds (sub_pos.mpr hz))] with n hn hf hbound
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh := div_pos hw hn'
  have he : x + n * (width / n) ≤ x+width := by rw [mul_div_cancel₀ _ hn'.ne']
  let S (p : K) := (q.data p).slots (n := n) x (width/n) hh
  have hpack (p : K) : Packed T (T-b) (S p) :=
    (q.data p).packed hh hf (hb.trans hstart.le) (by linarith) (he.trans hstop.le)
  have hsmall (p : K) : Packed (x+width) width (S p) :=
    (q.data p).packed hh hf (hb.trans hstart.le) (by linarith) he
  have hctrl (p : K) : Control T (T-b) (a p) := by
    refine ⟨(ha.valid p).smooth,(ha.valid p).compact,?_⟩
    rw [sub_sub_cancel]
    exact (ha.valid p).support
  refine ⟨hh,fun p => ?_,?_,?_⟩
  · obtain ⟨h,hzero⟩ := (hpack p).background (hctrl p)
    have hsub := h.support
    rw [sub_sub_cancel] at hsub
    refine ⟨h.smooth,h.compact,hsub,hzero.trans (ha.valid p).zero,?_⟩
    intro t ht
    have heps := ((hpack p).perturbation (hctrl p)
      (mul_nonneg hh.le q.base.coeff_nonneg) ((q.data p).slot_bound x hh hf.1) t).trans_lt hbound
    change |primitive (a p + train (S p)) t| < ζ'
    have h₀ : |primitive (a p) t| < ζ := (ha.valid p).small t ht
    have he := abs_sub_abs_le_abs_sub (primitive (a p + train (S p)) t) (primitive (a p) t)
    linarith
  · obtain ⟨J,hJ,hj,hk⟩ := ha.common
    refine ⟨J ∪ Icc x (x+width),hJ.union isCompact_Icc,
      union_subset hj (fun y hy => ⟨hstart.trans_le hy.1,hy.2.trans_lt hstop⟩),?_⟩
    intro p
    have hs := (hsmall p).control.support
    rw [add_sub_cancel_right] at hs
    exact (tsupport_add _ _).trans (union_subset_union (hk p) (hs.trans Ioo_subset_Icc_self))
  · intro k
    apply ((ha.joint k).add (q.signals_continuous n x hh k)).congr
    rintro ⟨p,t⟩
    have h₁ : ContDiff ℝ k (a p) := (ha.valid p).smooth.of_le (by simp)
    have h₂ : ContDiff ℝ k (q.signals n x (width/n) hh p) :=
      (hpack p).control.smooth.of_le (by simp)
    exact (iteratedDeriv_add (h₁.contDiffAt (x := t)) h₂.contDiffAt).symm

open LocalizedBoundary.Spatial Planar.ArcControl SingleControl.Inlet

/-- Each approximating experiment is a physical one-profile
Navier–Stokes motion with the same scalar input in both trace identities.
This proves existence and continuity of the actual endpoints. -/
theorem endpoints [CompactSpace K] (ha : Family K T b ζ a)
    (hz : ζ < ζ') (hw : 0 < width) (hb : 0 ≤ b) (hstart : b < x)
    (hstop : x + width < T) {Ω Γ : Set Plane} (dom : Domain Ω Γ)
    {c : Arcs Ω Γ} (p : Densities c) {φ : ℝ → ℝ}
    (hφ : Trace c φ) (hne : ∃ z, φ z ≠ 0) {ν : ℝ} (hν : 0 < ν)
    {u₀ : H Ω} (hu : u₀ ∈ Solenoidal Ω) {F : ℝ → H Ω}
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∀ᶠ n : ℕ in atTop, ∃ hh : 0 < width / (n:ℝ),
      let α := fun k => a k + q.signals n x (width / n) hh k
      Family K T b ζ' α ∧ ∃ U : C(K,X Ω), ∀ k, Ends p φ ν T u₀ F (α k) (U k) := by
  filter_upwards [q.family ha hz hw hb hstart hstop] with n hn
  obtain ⟨hh,hα⟩ := hn
  exact ⟨hh,hα,hα.endpoints dom p hφ hne hν hb (by linarith) hu hf⟩

end Program
end SingleControl.Pulse
