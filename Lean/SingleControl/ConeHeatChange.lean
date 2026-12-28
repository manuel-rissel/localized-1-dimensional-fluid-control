module
public import SingleControl.ConeHeatPacket

/-! # Matching the scalar solver's lift to the passive packet lift -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {z r : Scalar Ω} {D Y₀ : H Ω}
variable {s : Slot} {t : ℝ}

open SingleControl.Cone.Rough
variable {L δ θ : ℝ} {f : Frame L} {A E : Set Plane}
  {c : Arcs (interior A) Γ} {p : Densities c} {φ : ℝ → ℝ}
  {h : Domain (interior A) Γ} {a : Setup f c p φ} {C D₀ : ℝ}

variable {α : ℝ → ℝ}
def Setup.value (a : Setup f c p φ) (h : Domain (interior A) Γ) := read h a.smooth.continuous
def Setup.diff (a : Setup f c p φ) (h : Domain (interior A) Γ) :=
  read h (smooth_gradient a.smooth).continuous

variable [pa : GatePair]
variable {d : Chart (interior A) (frontier (interior A))} {w : HarmonicLifts d}
  {j : TraceLifts w}


omit pa in
private theorem label_length (hd : c.Aligned d) {y : ℝ} (hy : y ∈ Ioo (1:ℝ) 2) :
    d.L = c.L := by
  obtain ⟨_,_,_,hn,_,he⟩ := c.normal _ (Or.inl (c.inlet_mem (Ioo_subset_Icc_self hy)))
  have hb := congrArg norm (inlet_normal hd hy)
  rw [d.rate_inlet y (Ioo_subset_Icc_self hy),hd.normal y (Ioo_subset_Icc_self hy),
    norm_smul,norm_smul,he,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos c.pos,abs_of_pos d.L_pos,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn),
    mul_one,mul_one] at hb
  exact hb

theorem Setup.wall_eq (a : Setup f c p φ) (hφ : SingleControl.Inlet.Trace c φ)
    (j : TraceLifts w) (hd : c.Aligned d)
    (hp : GatePair.trace = Planar.InletProof.pull c ((3/2:ℝ) • φ)) (α : ℝ → ℝ) (t : ℝ) :
    EqOn (fun x => α t * a.ζ x) (fun x => Wall.scale α t * j.scalar.ζ x)
      (frontier (interior A)) := by
  intro x hx
  by_cases hi : x ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨y,hy,rfl⟩ := hi
    let z := Planar.Wall.label c.L y
    have he : c.inletPos z = y := by
      simp only [z,Arcs.inletPos,Planar.Wall.label,add_sub_cancel_left]
      field_simp [c.pos.ne']
    have hm : z ∈ Ioo (1:ℝ) 2 := c.inlet_iff.mp (by rwa [he])
    have hm' : z ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hm.1],by linarith [hm.2]⟩
    have hw := j.scalar.inlet z hm'
    rw [hd.inlet z (Ioo_subset_Icc_self hm),hp,Planar.InletProof.pull_inlet _ _ hm,he,
      label_length hd hm,Pi.smul_apply,smul_eq_mul] at hw
    dsimp only
    rw [a.inlet y hy,hw,Wall.scale]
    field_simp [c.pos.ne']
  · have hz : j.scalar.ζ x = 0 := by
      by_cases ho : x ∈ d.ξ '' Icc (1:ℝ) 4
      · obtain ⟨y,hy,rfl⟩ := ho
        have hn : y ∉ Ioo (1:ℝ) 2 := fun hu =>
          hi ⟨_,c.inlet_iff.mpr hu,(hd.inlet _ (Ioo_subset_Icc_self hu)).symm⟩
        rw [j.scalar.inlet y (label_open hy),hp,map_smul,Pi.smul_apply,
          Wall.pull_inlet_zero hφ y hn,smul_zero,zero_div]
      exact j.scalar.outer x hx ho
    dsimp only
    rw [a.off _ hx hi,hz,mul_zero,mul_zero]

theorem Setup.graph (a : Setup f c p φ) (h : Domain (interior A) Γ)
    (hφ : SingleControl.Inlet.Trace c φ) (j : TraceLifts w) (hd : c.Aligned d)
    (hp : GatePair.trace = Planar.InletProof.pull c ((3/2:ℝ) • φ)) (α : ℝ → ℝ) (t : ℝ) :
    DirichletGraph (α t • a.value h - Wall.scale α t • j.scalar.value)
      (α t • a.diff h - Wall.scale α t • liftGradient j) := by
  let u := fun x => α t * a.ζ x
  let v := fun x => Wall.scale α t * j.scalar.ζ x
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul a.smooth
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul j.scalar.smooth
  let b := Wall.scale α t
  refine Planar.WallData.smooth_zero h (hu.sub hv)
    (fun x hx => sub_eq_zero.mpr (a.wall_eq hφ j hd hp α t hx)) ?_ ?_
  · filter_upwards [Lp.coeFn_sub (α t • a.value h) (b • j.scalar.value),
      Lp.coeFn_smul (α t) (a.value h),Lp.coeFn_smul b j.scalar.value,
      read_ae h a.smooth.continuous,j.scalar.value_ae] with x hx h₁ h₂ h₃ h₄
    exact hx.trans (by rw [Pi.sub_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,
      show a.value h x = _ from h₃,h₄]; rfl)
  · filter_upwards [Lp.coeFn_sub (α t • a.diff h) (b • liftGradient j),
      Lp.coeFn_smul (α t) (a.diff h),Lp.coeFn_smul b (liftGradient j),
      read_ae h (smooth_gradient a.smooth).continuous,gradTest_ae _ _ j.scalar.smooth j.scalar.compact]
      with x hx h₁ h₂ h₃ h₄
    refine hx.trans ?_
    rw [Pi.sub_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,
      show a.diff h x = _ from h₃,show liftGradient j x = _ from h₄]
    change _ = Spatial.gradient (u-v) x
    rw [Planar.WallData.sub_gradient hu hv]
    change α t • gradMap _ - b • gradMap _ = gradMap (fderiv ℝ u x) - gradMap (fderiv ℝ v x)
    unfold u v
    rw [fderiv_const_mul (a.smooth.differentiable (by simp) x) _,
      fderiv_const_mul (j.scalar.smooth.differentiable (by simp) x) _,map_smul,map_smul]

end SingleControl.Cone.Passive
