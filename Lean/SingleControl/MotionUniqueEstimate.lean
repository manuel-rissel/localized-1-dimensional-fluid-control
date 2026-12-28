module
public import SingleControl.MotionUniqueBalance
public import SingleControl.MotionUniquePower

/-!
# Stability down to a finite-energy initial datum

The kinetic energy is continuous up to zero. Its dissipation and the
Gronwall coefficient are integrable there. Passing the lower endpoint
to zero requires no initial enstrophy or gradient estimate.
-/

@[expose] public noncomputable section
namespace SingleControl.Wall.Kinetic
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane}

variable {T : ℝ}

private theorem primitive_continuous {f : ℝ → ℝ} (hT : 0 ≤ T) (hi : IntegrableOn f (Icc 0 T)) :
    ContinuousOn (fun s => ∫ t in (0:ℝ)..s, f t) (Icc 0 T) := by
  rw [← uIcc_of_le hT] at hi ⊢
  exact intervalIntegral.continuousOn_primitive_interval hi

private theorem primitive_sub {f : ℝ → ℝ} (hi : IntegrableOn f (Icc 0 T))
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    ((∫ s in (0:ℝ)..b, f s) - ∫ s in (0:ℝ)..a, f s) = ∫ s in a..b, f s :=
  intervalIntegral.integral_interval_sub_left
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mpr
      (hi.mono_set (Icc_subset_Icc_right hb.2)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
      (hi.mono_set (Icc_subset_Icc_right ha.2)))

private theorem initial_bound {q g : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 T))
    (hg : IntegrableOn g (Icc 0 T))
    (he : ∀ a ∈ Ioo 0 T, ∀ b ∈ Icc a T, q b - q a ≤ ∫ s in a..b, g s)
    (t : ℝ) (ht : t ∈ Icc 0 T) : q t ≤ q 0 + ∫ s in (0:ℝ)..t, g s := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h]
  let R (x : ℝ) := q x - ∫ s in (0:ℝ)..x, g s
  have hc : ContinuousOn R (closure (Ioo 0 t)) := by
    rw [closure_Ioo h.ne]
    exact (hq.sub (primitive_continuous (h.le.trans ht.2) hg)).mono (Icc_subset_Icc_right ht.2)
  have hp (s : ℝ) (hs : s ∈ Ioo 0 t) : R t ≤ R s := by
    have hst := hs.2.trans_le ht.2
    have hi := he s ⟨hs.1,hst⟩ t ⟨hs.2.le,ht.2⟩
    rw [← primitive_sub hg ⟨hs.1.le,hst.le⟩ ht] at hi
    unfold R
    linarith only [hi]
  have hm : (0:ℝ) ∈ closure (Ioo 0 t) := by
    rw [closure_Ioo h.ne]; exact left_mem_Icc.mpr h.le
  have H := le_on_closure (f := fun _ => R t) (g := R) hp continuousOn_const hc hm
  simpa only [R,intervalIntegral.integral_same,sub_zero,sub_le_iff_le_add] using H

theorem estimate {z d k : ℝ → ℝ} (hz : ContinuousOn z (Icc 0 T))
    (hd : IntegrableOn d (Icc 0 T)) (hk : IntegrableOn k (Icc 0 T))
    (hd0 : ∀ t, 0 ≤ d t) (hk0 : ∀ t, 0 ≤ k t)
    (he : ∀ a ∈ Ioo 0 T, ∀ b ∈ Icc a T,
      z b - z a + (∫ s in a..b, d s) ≤ ∫ s in a..b, k s * z s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    z t + (∫ s in (0:ℝ)..t, d s) ≤ Real.exp (∫ s in (0:ℝ)..t, k s) * z 0 := by
  let q (s : ℝ) := z s + ∫ r in (0:ℝ)..s, d r
  have hq : ContinuousOn q (Icc 0 T) := hz.add (primitive_continuous (ht.1.trans ht.2) hd)
  have hinc (a : ℝ) (ha : a ∈ Ioo 0 T) (b : ℝ) (hb : b ∈ Icc a T) :
      q b - q a ≤ ∫ s in a..b, k s * z s := by
    unfold q
    rw [add_sub_add_comm,primitive_sub hd (Ioo_subset_Icc_self ha) ⟨ha.1.le.trans hb.1,hb.2⟩]
    exact he a ha b hb
  apply gronwall_majorant hq hk (Eventually.of_forall hk0) _ t ht
  intro s hs
  have hh := initial_bound hq (hk.mul_continuousOn hz isCompact_Icc) hinc s hs
  rw [show q 0 = z 0 by simp [q]] at hh
  have hi {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T)) :
      IntervalIntegrable (fun r => k r * w r) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      ((hk.mul_continuousOn hw isCompact_Icc).mono_set (Icc_subset_Icc_right hs.2))
  refine hh.trans (add_le_add le_rfl (intervalIntegral.integral_mono_on hs.1 (hi hz) (hi hq) ?_))
  intro r hr
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hr.1 (fun x _ => hd0 x))) (hk0 r)

private theorem work_integrable {a b : ℝ} {z A : ℝ → H Ω}
    (hz : ContinuousOn z (Icc a b)) (hA : MemLp A 2 (volume.restrict (Icc a b))) :
    IntegrableOn (fun t => ⟪turnField Ω (z t),A t⟫_ℝ) (Icc a b) := by
  have hg : MemLp (fun t => turnField Ω (z t)) 2 (volume.restrict (Icc a b)) :=
    ((turnField Ω).continuous.comp_continuousOn hz).memLp_of_subset_isCompact
      isCompact_Icc measurableSet_Icc (Subset.refl _)
  refine (hg.norm.integrable_mul hA.norm).mono'
    (hg.aestronglyMeasurable.inner hA.aestronglyMeasurable) ?_
  filter_upwards with t
  exact abs_real_inner_le_norm _ _

theorem integrate_power {a b : ℝ} {z A : ℝ → H Ω} {d k : ℝ → ℝ}
    (ha : 0 < a) (hb : b ∈ Icc a T)
    (hz : ContinuousOn z (Icc 0 T)) (hA : MemLp A 2 (volume.restrict (Icc a b)))
    (hd : IntegrableOn d (Icc 0 T)) (hk : IntegrableOn k (Icc 0 T))
    (he : ‖z b‖^2 - ‖z a‖^2 = 2 * ∫ s in a..b, ⟪turnField Ω (z s),A s⟫_ℝ)
    (hp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 2 * ⟪turnField Ω (z t),A t⟫_ℝ + d t ≤ k t * ‖z t‖^2) :
    ‖z b‖^2 - ‖z a‖^2 + (∫ t in a..b, d t) ≤ ∫ t in a..b, k t * ‖z t‖^2 := by
  have hs : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.le hb.2
  have hi : IntervalIntegrable (fun s => 2 * ⟪turnField Ω (z s),A s⟫_ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mpr
      ((work_integrable (hz.mono hs) hA).const_mul 2)
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mpr (hd.mono_set hs)
  have hq : IntervalIntegrable (fun s => k s * ‖z s‖^2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mpr
      ((hk.mul_continuousOn (hz.norm.pow 2) isCompact_Icc).mono_set hs)
  rw [he,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hi hj]
  exact intervalIntegral.integral_mono_ae_restrict hb.1 (hi.add hj) hq
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hb.2)
      (Motion.restrict_positive hp ha))

end SingleControl.Wall.Kinetic

namespace SingleControl.Wall.Motion
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}
  {ν T : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ} (m n : Motion p φ ν T F α)


theorem dissipation_integrable :
    IntegrableOn (fun s => ν/2 * ‖m.vort s - n.vort s‖^2) (Icc 0 T) :=
  ((m.vort_memLp.sub n.vort_memLp).integrable_norm_pow (by norm_num)).const_mul _

/-- Stability in kinetic energy and integrated vorticity, starting at zero. -/
theorem stability (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    {C K : ℝ} (hC : Kinetic.ScalarLady Ω C) (l : VelocityInterpolation Ω K)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖m.U t - n.U t‖^2 + (∫ s in (0:ℝ)..t, ν/2 * ‖m.vort s - n.vort s‖^2) ≤
      Real.exp (∫ s in (0:ℝ)..t, m.growth C K s) * ‖m.U 0 - n.U 0‖^2 := by
  obtain ⟨P,hp⟩ := m.transport dom
  obtain ⟨Q,hq⟩ := n.transport dom
  have hz : ContinuousOn (fun s => m.U s - n.U s) (Icc 0 T) := m.continuous.sub n.continuous
  have h0 (s : ℝ) : 0 ≤ m.growth C K s := by unfold growth; positivity
  refine Kinetic.estimate (hz.norm.pow 2) (m.dissipation_integrable n)
    (m.growth_integrable C K) (fun _ => by positivity) h0 ?_ t ht
  intro a ha b hb
  exact Kinetic.integrate_power (Ω := Ω) (z := fun s => m.U s - n.U s)
    (A := fun s => m.totalFlux P s - n.totalFlux Q s) ha.1 hb hz
    (m.diff_flux_memLp n hp hq hf ha.1 hb.2) (m.dissipation_integrable n)
    (m.growth_integrable C K) (m.kinetic_balance n dom hp hq hf ha.1 ha.2 hb)
    (m.kinetic_power n dom hν l hC hp hq)

end SingleControl.Wall.Motion
