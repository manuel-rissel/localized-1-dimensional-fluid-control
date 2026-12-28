module
public import SingleControl.InvisibleHeat

/-! # Modal formula for the actual lifted forcing -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank
open scoped ContDiff

variable {a : ℝ}

def source (ν r Z H : ℝ) (u : ℝ → ℝ) (s : ℝ) :=
  -(ν*r*u s*(Z-H)) - deriv u s * Z

theorem source_continuous (ν r Z H : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous (source ν r Z H u) :=
  ((continuous_const.mul hu.continuous).mul continuous_const).neg.sub
    ((hu.continuous_deriv (by simp)).mul continuous_const)

theorem source_gain (hat : a < T) (ν r Z H : ℝ) (u : space a T true) :
    (∫ t in (0:ℝ)..(T-a), Real.exp (ν*r*(t-(T-a))) * source ν r Z H u.val (a+t)) =
      gain ν T r u.val * H := by
  let w := fun s => Real.exp (ν*r*(s-T))
  have hw : Continuous w := by unfold w; fun_prop
  have hh : (∫ t in (0:ℝ)..(T-a), Real.exp (ν*r*(t-(T-a))) * source ν r Z H u.val (a+t)) =
      ∫ s in a..T, w s * source ν r Z H u.val s := by
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := T-a)
      (fun s => w s * source ν r Z H u.val s) a
    rw [add_zero,add_sub_cancel] at h
    refine Eq.trans ?_ h
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [w]
    rw [show t-(T-a) = a+t-T by ring]
  rw [hh]

  have h₁ := gain_by_parts hat u.val.contDiff u.property.1 ν r
  have h₂ : (∫ s in a..T, w s * deriv u.val s) = -gain ν T r u.val := by
    unfold gain
    rw [moment_eq hat (tsupport_deriv_subset.trans u.property.1),neg_neg]
  rw [moment_eq hat u.property.1] at h₁
  have h₃ : (∫ s in a..T, w s * source ν r Z H u.val s) =
      ∫ s in a..T, -(ν*r*(Z-H)) * (w s * u.val s) - Z * (w s * deriv u.val s) := by
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [source]
    ring
  have hv := u.val.contDiff
  rw [h₃,intervalIntegral.integral_sub
    (f := fun s => -(ν*r*(Z-H)) * (w s * u.val s)) (g := fun s => Z * (w s * deriv u.val s))
    ((continuous_const.mul (hw.mul hv.continuous)).intervalIntegrable _ _)
    ((continuous_const.mul (hw.mul (hv.continuous_deriv (by simp)))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,h₂,h₁]
  unfold w
  ring

variable {B : Background Ω}

theorem wallLinear_pairing (ht : 0 < T-a) (n : Action B) (ν : ℝ)
    (u : space a T true) (G : H Ω) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (T-a)),
      ⟪G,wallLinear ht ν n (weaken a T true u) t⟫_ℝ =
        -(ν * (2/3) * u.val (a+t) * ⟪G,turnField Ω n.L⟫_ℝ)
          - (2/3) * deriv u.val (a+t) * ⟪G,turnField Ω (B.j.val 0)⟫_ℝ := by
  let v := weaken a T true u
  let X := multiple ht (ν • n.L) (amplitude a T v)
  let Y := multiple ht (B.j.val 0) (EndpointRank.rate a T v)
  filter_upwards [rotate_ae (-X-Y),Lp.coeFn_sub (-X) Y,Lp.coeFn_neg X,
    multiple_ae ht (ν • n.L) (amplitude a T v),
    multiple_ae ht (B.j.val 0) (EndpointRank.rate a T v),ae_restrict_mem measurableSet_Icc]
    with t he hs hn hx hy ht'
  change ⟪G,rotate Ω (T-a) (-X-Y) t⟫_ℝ = _
  rw [he,hs,Pi.sub_apply,hn,Pi.neg_apply]
  dsimp [X,Y]
  rw [hx ht',hy ht']
  simp only [v,amplitude,EndpointRank.rate,smul_apply,ContinuousMap.smul_apply,
    signal_at u ht',slope_at u ht',smul_eq_mul,map_sub,map_neg,map_smul,inner_sub_right,
    inner_neg_right,real_inner_smul_right]
  ring

variable [pa : GatePair] {d : Chart Ω Γ} {w : HarmonicLifts d}

theorem wall_mode (l : TraceLifts w)
    (hB : B.j.val = l.velocity.second.val +
      (reconstruction w.mean.dom.curl_bijective l.scalar.value).val)
    (n : Action B) {U : Switched.Stream} (hu : U.Harmonic Ω)
    {Z : Scalar Ω} (hZ : ⇑Z =ᵐ[volume.restrict Ω] U.ψ)
    (he : EqOn U.ψ l.scalar.ζ (frontier Ω)) (m : DirichletModes Ω)
    (ht : 0 < T-a) (u : space a T true) {s : State Ω (T-a)}
    (hs : Heat ν 0 (wallLinear ht ν n (weaken a T true u)) s) (i : m.ι) :
    ⟪m.e i,s.1 ⟨T-a,right_mem_Icc.mpr ht.le⟩⟫_ℝ =
      gain ν T (m.l i) u.val * ⟪m.e i,(2/3:ℝ) • Z⟫_ℝ := by
  obtain ⟨h₁,h₂⟩ := lift_coefficients l hB n hu hZ he m i
  let A := (2/3:ℝ) * ⟪m.e i,l.scalar.value⟫_ℝ
  let C := ⟪m.e i,(2/3:ℝ) • Z⟫_ℝ
  let f := source ν (m.l i) A C u.val
  have hf : Continuous (fun t => f (a+t)) :=
    (source_continuous _ _ _ _ u.val.contDiff).comp (continuous_const.add continuous_id)
  refine (heat_mode ht m i hs hf ?_).trans (source_gain (sub_pos.mp ht) ν _ A C u)
  filter_upwards [wallLinear_pairing ht n ν u (m.G i)] with t h
  rw [h,h₁,h₂,inner_sub_right]
  dsimp [f,source,A,C]
  rw [real_inner_smul_right]
  ring

end SingleControl.Invisible
