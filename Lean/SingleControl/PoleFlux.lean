module
public import SingleControl.PoleData
public import SingleControl.Green
public import SingleControl.InletCoordinates

/-! # Flux of a Wronskian on the physical inlet -/

@[expose] public noncomputable section
namespace SingleControl.Pole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl FlowAnalysis.PlanarHarmonic
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {z : Plane}

open SingleControl.Separate
variable {c : Arcs Ω Γ} {d : Chart Ω (frontier Ω)} {H U : Plane → ℝ}

def flux (H U : Plane → ℝ) (x : Plane) : Plane :=
  (H x * fderiv ℝ U x (1,0) - U x * fderiv ℝ H x (1,0),
    H x * fderiv ℝ U x (0,1) - U x * fderiv ℝ H x (0,1))

theorem flux_smooth (hh : ContDiff ℝ ∞ H) (hu : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (flux H U) := by
  have h (e : Plane) : ContDiff ℝ ∞ (fun x =>
      H x * fderiv ℝ U x e - U x * fderiv ℝ H x e) :=
    (hh.mul ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).sub
    (hu.mul ((hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))
  exact (h _).prodMk (h _)

theorem flux_wall (c : Arcs Ω Γ) (s : ℝ) (hh : H (c.ξ s) = 0) :
    Transit.dot (c.n s 0,c.n s 1) (flux H U (c.ξ s)) = U (c.ξ s) * wallD c H s := by
  have he : -(Rigidity.inlet c).normal s =
      -(c.n s 0 • ((1,0) : Plane) + c.n s 1 • ((0,1) : Plane)) := by
    ext <;> simp [Rigidity.Arc.normal,Rigidity.inlet]
  rw [wallD,he,map_neg,map_add,map_smul,map_smul]
  simp [Transit.dot,flux,hh]
  ring

def weight (c : Arcs Ω Γ) (H U : Plane → ℝ) (y : ℝ) : ℝ :=
  c.L * (Ioo 0 c.L).indicator (fun s => U (c.ξ s) * wallD c H s) (c.inletPos y)

theorem weight_off {y : ℝ} (hy : y ∉ Ioo (1:ℝ) 2) : weight c H U y = 0 := by
  rw [weight,indicator_of_notMem (mt c.inlet_iff.mp hy),mul_zero]

theorem weight_integral (c : Arcs Ω Γ) (H U : Plane → ℝ) :
    (∫ y in Ioo (0:ℝ) 5, weight c H U y) =
      ∫ s in Ioo (0:ℝ) c.L, U (c.ξ s) * wallD c H s := by
  have hi := Densities.integral_affine
    ((Ioo 0 c.L).indicator (fun s => U (c.ξ s) * wallD c H s)) 0 1 c.pos
  simp only [zero_add,integral_indicator measurableSet_Ioo] at hi
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0:ℝ) 5)
    (f := weight c H U) fun y hy =>
    weight_off (fun h => hy ⟨by linarith [h.1],by linarith [h.2]⟩)).trans hi

theorem weight_point (hd : c.Aligned d)
    (hh : ∀ x ∈ frontier Ω, H x = 0)
    (hu : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → U x = 0)
    {y : ℝ} (hy : y ∈ Ioo 0 5) :
    weight c H U y =
      d.rate y * Transit.dot (d.n y 0,d.n y 1) (flux H U (d.ξ y)) := by
  have hw := hh _ (d.image hy)
  by_cases h : y ∈ Ioo (1:ℝ) 2
  · have hi := Ioo_subset_Icc_self h
    rw [hd.inlet _ hi] at hw
    rw [weight,indicator_of_mem (c.inlet_iff.mpr h),d.rate_inlet _ hi,
      Reversal.length_match hd,hd.normal _ hi,hd.inlet _ hi,flux_wall _ _ hw]
  · have hx : d.ξ y ∉ c.ξ '' Ioo 0 c.L := by
      rintro ⟨s,hs,he⟩
      obtain ⟨z,hz,rfl⟩ := Separate.inlet_label hs
      rw [← hd.inlet _ (Ioo_subset_Icc_self hz)] at he
      have hz' : z ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      exact h ((d.inj hz' hy he) ▸ hz)
    simp [weight_off h,flux,hw,hu _ (d.image hy) hx,Transit.dot]

theorem weight_continuous (hd : c.Aligned d) (hX : Continuous (flux H U))
    (hh : ∀ x ∈ frontier Ω, H x = 0)
    (hu : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → U x = 0) :
    ContinuousOn (weight c H U) (Ioo 0 5) := by
  have hn (i : Fin 2) : ContinuousOn (fun t => d.n t i) (Ioo 0 5) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).continuous.comp_continuousOn
      d.normal_smooth.continuousOn
  have hf := hX.comp_continuousOn d.smooth.continuousOn
  exact (d.rate_smooth.continuous.continuousOn.mul (((hn 0).mul hf.fst).add
    ((hn 1).mul hf.snd))).congr (fun _ hy => weight_point hd hh hu hy)

end SingleControl.Pole
