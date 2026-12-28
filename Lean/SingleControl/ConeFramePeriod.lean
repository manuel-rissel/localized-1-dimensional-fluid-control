module
public import SingleControl.ConeFrameNormal

/-! # Smooth periodization of inlet traces and its exact wall response -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
set_option maxHeartbeats 600000

variable {L δ : ℝ} {f : Frame L} {A E Γ : Set Plane} {c : Arcs (interior A) Γ}
  {dom : Domain (interior A) Γ}
variable {θ : ℝ} {p : Densities c} {φ : ℝ → ℝ} {Y : Plane → Plane}
  {m : ℕ} {d : ListData m}

/-- Extension by zero onto the rest of the wall in the coordinate of
the tube, repeated over all periods. -/
def fullTrace (f : Frame L) (θ : ℝ) (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  φ (toIcoMod f.length 0 (s-θ))

theorem fullTrace_periodic (f : Frame L) (θ : ℝ) (φ : ℝ → ℝ) :
    Function.Periodic (fullTrace f θ φ) L := by
  intro s
  simp only [fullTrace,add_sub_right_comm s L θ,toIcoMod_add_right]

theorem fullTrace_shift (f : Frame L) (θ : ℝ) (φ : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ico 0 L) :
    fullTrace f θ φ (θ+y) = φ y := by
  simp only [fullTrace,add_sub_cancel_left,
    (toIcoMod_eq_self f.length).mpr (show y ∈ Ico 0 (0+L) by simpa using hy)]

theorem AlignedFrame.smooth (h : AlignedFrame f c θ) (hφ : SingleControl.Inlet.Trace c φ) :
    ContDiff ℝ ∞ (fullTrace f θ φ) := by
  have he {y : ℝ} (hy : y ∈ Ioo (c.L-L) L) : φ (toIcoMod f.length 0 y) = φ y := by
    rcases le_or_gt 0 y with hy₀|hy₀
    · rw [(toIcoMod_eq_self f.length).mpr ⟨hy₀,by simpa using hy.2⟩]
    rw [← toIcoMod_add_right f.length 0 y,(toIcoMod_eq_self f.length).mpr
      ⟨by linarith [hy.1,c.pos],by linarith⟩,
      hφ.off (y+L) (fun hh => by linarith [hy.1,hh.2]),hφ.off y (fun hh => by linarith [hh.1])]
  apply contDiff_iff_contDiffAt.mpr
  intro s
  let n := toIcoDiv f.length 0 (s-θ)
  let g : ℝ → ℝ := fun t => t-θ-n • L
  have hg : ContDiff ℝ ∞ g := (contDiff_id.sub contDiff_const).sub contDiff_const
  have hs : g s ∈ Ioo (c.L-L) L := by
    have hi := toIcoMod_mem_Ico' f.length (s-θ)
    exact ⟨lt_of_lt_of_le (sub_neg.mpr h.1) hi.1,hi.2⟩
  refine (hφ.smooth.comp hg).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hg.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hs)] with t ht
  simpa only [g,toIcoMod_sub_zsmul,Function.comp_apply,fullTrace] using he ht

/-- The inlet flux prescribed by the single profile. -/
def InletFlux {Ω : Set Plane} {c : Arcs Ω Γ} (p : Densities c)
    (Y : Plane → Plane) : Prop :=
  ∀ y ∈ Ioo 0 c.L, Transit.dot (c.n y 0,c.n y 1) (Y (c.ξ y)) = -p.u y

/-- One vector of the effective cone, with the specified shape and amplitude. -/
def Generated {Ω : Set Plane} {c : Arcs Ω Γ} (p : Densities c)
    (φ : ℝ → ℝ) (d : ListData m) (j : Fin m) (a : Rough.BoundaryData c) : Prop :=
  ⇑a =ᵐ[Inlet.ds c] fun y => d.A j * φ y * (d.valid j).M (d.A j * (p.v - p.u) y)

theorem AlignedFrame.normal (h : AlignedFrame f c θ)
    (ξ : Plane → ℝ) {y : ℝ} (hy : y ∈ Icc 0 c.L) :
    f.normal ξ (θ+y) = normalDerivative c ξ y := by
  rw [Frame.normal,← Planar.WallData.gradient_pair,(h.2 y hy).1,(h.2 y hy).2,
    real_inner_comm,normalDerivative]

theorem AlignedFrame.flux (h : AlignedFrame f c θ) (hY : InletFlux p Y) {y : ℝ}
    (hy : y ∈ Ioo 0 c.L) : f.flux Y (θ+y) = -p.u y := by
  obtain ⟨h₁,h₂⟩ := h.2 y (Ioo_subset_Icc_self hy)
  rw [Frame.flux,h₁,← hY y hy,← h₂]
  simp [dot,vector,Transit.dot,mul_comm]

private theorem translate_period {u : ℝ → ℝ} (hp : Function.Periodic u L)
    (hL : 0 < L) (θ : ℝ) :
    (∫ s in Ico 0 L, u s) = ∫ y in Ico 0 L, u (θ+y) := by
  have he := hp.intervalIntegral_add_eq 0 θ
  rw [zero_add] at he
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL.le,← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_comp_add_left,add_zero,he]

/-- Translation of the entire cell response to the physical inlet.
This does not require a smoothness assumption on the test. -/
theorem AlignedFrame.response_eq (h : AlignedFrame f c θ)
    (hY : InletFlux p Y) (hφ : SingleControl.Inlet.Trace c φ)
    (ξ : Plane → ℝ) {j : Fin m} {a : Rough.BoundaryData c} (ha : Generated p φ d j a) :
    response f Y d (fun _ => fullTrace f θ φ) ξ j =
      ∫ y in region c, a y * normalDerivative c ξ y := by
  let v := fun y => d.A j * φ y * (d.valid j).M (d.A j * (p.v - p.u) y) *
    normalDerivative c ξ y
  have hoff (y : ℝ) (hy : y ∉ Ioo 0 c.L) : v y = 0 := by simp [v,hφ.off y hy]
  let u := fun s => direction f Y d (fun _ => fullTrace f θ φ) j s * f.normal ξ s
  have hp : Function.Periodic u L := by
    intro s
    simp only [u,direction,fullTrace_periodic f θ φ s,f.period_flux Y s,
      Frame.normal,f.period s,f.periodN s]
  refine (translate_period hp f.length θ).trans ?_
  have he : EqOn (fun y => u (θ+y)) v (Ico 0 L) := by
    intro y hy
    simp only [u,direction,fullTrace_shift f θ φ hy,v]
    by_cases hz : φ y = 0
    · simp [hz]
    have hi : y ∈ Ioo 0 c.L := by_contra fun hn => hz (hφ.off _ hn)
    rw [h.flux hY hi,h.normal ξ (Ioo_subset_Icc_self hi),(Inlet.flux_inlet p hφ hz).1]
  rw [setIntegral_congr_fun measurableSet_Ico he,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ico 0 L) (f := v) (fun y hy =>
      hoff y (fun hi => hy ⟨hi.1.le,hi.2.trans h.1⟩)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := region c) (f := v)
      (fun y hy => hoff y (fun hi => hy (Or.inl hi)))]
  apply integral_congr_ae
  filter_upwards [ha] with y hy
  rw [hy]

end SingleControl.Cone.Rough
