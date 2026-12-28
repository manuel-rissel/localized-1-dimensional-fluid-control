module

public import Planar.InteriorProof.SeedFlux
import PDE.Analysis.MeasureTheory.Lp.Continuous

/-! # A pulse estimate up to the first exit from a vorticity ball -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

/-- Energy comparison up to the first crossing of the prescribed radius.
The accumulated error controls every earlier interval. -/
theorem barrier {z : ℝ → Scalar Ω} {G A : ℝ → H Ω}
    (hw : WeakFlux T z A) (hz : ContinuousOn z (Icc 0 T))
    (ha : MemLp A 2 τ) (hd : MemLp G 2 τ) (hg : ∀ᵐ t ∂τ, DirichletGraph (z t) (G t))
    {s r : ℝ} (hs : s ∈ Icc 0 T) (hr : 0 < r)
    {f : ℝ → ℝ} (hi : IntegrableOn f (Icc 0 T))
    (hf : ∀ t, 0 ≤ f t)
    (hp : ∀ᵐ t ∂τ, ‖z t‖ ≤ r → 2 * ⟪G t,A t⟫_ℝ ≤ f t)
    (hsmall : ‖z s‖^2 + (∫ t in s..T, f t) < r^2) : ‖z T‖ < r := by
  by_contra! hbad
  let S := Icc s T ∩ (fun t => ‖z t‖) ⁻¹' Ici r
  have hcl : IsClosed S := (hz.norm.mono (Icc_subset_Icc_left hs.1)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici
  obtain ⟨b,⟨hb,hb'⟩,hl⟩ := (isCompact_Icc.of_isClosed_subset hcl
    (inter_subset_left (t := (fun t => ‖z t‖) ⁻¹' Ici r))).exists_isLeast
      ⟨T,⟨hs.2,le_rfl⟩,hbad⟩
  have hsub : Icc s b ⊆ Icc 0 T := Icc_subset_Icc hs.1 hb.2
  let R (t : ℝ) := ⟪G t,A t⟫_ℝ
  have hR : IntegrableOn R (Icc 0 T) :=
    (hd.norm.integrable_mul ha.norm).mono'
      (hd.aestronglyMeasurable.inner ha.aestronglyMeasurable)
      (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  have hRp (t : ℝ) (ht : t ∈ Icc 0 T) : IntervalIntegrable R volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hR.mono_set (Icc_subset_Icc_right ht.2))
  have hb₀ : b ∈ Icc (0:ℝ) T := ⟨hs.1.trans hb.1,hb.2⟩
  have he : ‖z b‖^2 - ‖z s‖^2 = ∫ t in s..b, 2 * R t := by
    rw [intervalIntegral.integral_const_mul,← intervalIntegral.integral_interval_sub_left
      (hRp b hb₀) (hRp s hs),mul_sub]
    unfold R
    rw [← hw.chain hz ha hd hg hb₀,← hw.chain hz ha hd hg hs]
    ring
  have hle : (∫ t in s..b, 2 * R t) ≤ ∫ t in s..b, f t := by
    rw [intervalIntegral.integral_of_le hb.1,intervalIntegral.integral_of_le hb.1,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    have sub := Ioo_subset_Icc_self.trans hsub
    apply integral_mono_ae ((hR.mono_set sub).const_mul 2) (hi.mono_set sub)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hp,
      ae_restrict_mem measurableSet_Ioo] with t ht htb
    refine ht (le_of_not_gt fun h => ?_)
    exact (not_le.mpr htb.2) (hl ⟨⟨htb.1.le,htb.2.le.trans hb.2⟩,h.le⟩)
  have hi' : IntervalIntegrable f volume s T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr (hi.mono_set (Icc_subset_Icc_left hs.1))
  have hle' := intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2
    (Eventually.of_forall hf) hi'
  have hr' : r ≤ ‖z b‖ := hb'
  linarith only [he,hle,hle',hsmall,pow_le_pow_left₀ hr.le hr' 2]

theorem estimate (dom : Domain Ω Γ) (hν : 0 < ν) {w : X Ω}
    (hw : curl Ω w ∈ TestSpace Ω) (q : TestSpace Ω) (M r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → H Ω}, MemLp F 2 τ →
      ∀ {g α : ℝ → ℝ}, (∀ t, HasDerivAt g (α t) t) → Continuous α →
      (∀ t ∈ Icc 0 T, |g t| ≤ M) →
      ∀ {x : H Ω} {a : EnergyVelocity Ω ν T x (load F (val Ω w) α)} (u : CurlPath a),
      ∀ s ∈ Icc 0 T, g s = 0 →
      ‖u.z s - q.val‖^2 + ((T - s)*C + (3/ν)*(∫ t in s..T, ‖F t‖^2)) < r^2 →
      ‖u.z T - (q.val + g T • curl Ω w)‖ < r := by
  let p : TestSpace Ω := ⟨curl Ω w,hw⟩
  obtain ⟨C,hC,hpow⟩ := power dom hν p q M r
  refine ⟨C,hC,?_⟩
  intro F hf g α hg ha hM x a u s hs hgs hsmall
  have hc : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  let P (t : ℝ) := α t • turnField Ω (val Ω w)
  let Q (t : ℝ) := q.val + g t • curl Ω w
  let D (t : ℝ) := testGrad Ω (q + g t • p)
  have hd : Continuous D := by
    simp only [D,map_add,map_smul]
    exact continuous_const.add (hc.smul continuous_const)
  have hp : MemLp P 2 τ := (ha.smul continuous_const).continuousOn.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hd' : MemLp D 2 τ := hd.continuousOn.memLp_of_subset_isCompact isCompact_Icc
    measurableSet_Icc (Subset.refl _)
  have he := u.equation.sub (primitive_flux w q.val hg ha) u.flux hp
  have hi : IntegrableOn (fun t => ‖F t‖^2) (Icc 0 T) := hf.integrable_norm_pow (by norm_num)
  have hi' : IntegrableOn (fun t => C + (3/ν) * ‖F t‖^2) (Icc 0 T) :=
    (integrable_const C).add (hi.const_mul _)
  refine barrier he (u.continuous.sub
    (continuous_const.add (hc.smul continuous_const)).continuousOn)
    (u.flux.sub hp) (u.dissipation.sub hd') ?_ hs hr hi' (fun t => by positivity) ?_ ?_
  · filter_upwards [u.gradient] with t ht using ht.sub (graph (q + g t • p))
  · filter_upwards [u.gradient,u.agrees,ae_restrict_mem measurableSet_Icc] with t ht hu ht'
    rw [hu] at ht
    simp only [Pi.sub_apply,hu]
    have hcancel :
        curlFlux ν (a.w t) (u.G t) (load F (val Ω w) α t) - P t =
        curlFlux ν (a.w t) (u.G t) (F t) := by
      rw [load,curlFlux,curlFlux,map_add,map_smul]
      unfold P
      abel
    rw [hcancel]
    exact hpow (g t) (hM t ht') _ _ (F t) ht
  · have hh : IntervalIntegrable (fun t => ‖F t‖^2) volume s T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr (hi.mono_set (Icc_subset_Icc_left hs.1))
    simp only [Pi.sub_apply,hgs,zero_smul,add_zero]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hh.const_mul _),
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
    exact hsmall

end Planar.Interior.Seed
