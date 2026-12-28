module
public import SingleControl.DriftCompareHeat
public import Boundary.ControlTime

/-! # Intrinsic smooth scalar traces, prescribed drift and a curl source -/

@[expose] public noncomputable section
namespace SingleControl.DriftCompare
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {ν T : ℝ}
  {D : ℝ → H Ω} {z : Scalar Ω} {G : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open Wall.Kinetic Planar.FreeControl Planar.WallData
variable {c : Planar.WallData.Wall dom} {φ : ℝ → Plane → ℝ} {x : Scalar Ω}
  {w : ℝ → Scalar Ω} {W F : ℝ → H Ω}

/-- Smoothness is imposed only along the actual arclength parametrization. -/
def SmoothTrace (c : Planar.WallData.Wall dom) (φ : ℝ → Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun x : ℝ × ℝ => φ x.1 (c.path x.2))

theorem SmoothTrace.controls (h : SmoothTrace c φ) (T : ℝ) :
    Controls c T (fun (_ : Unit) _ _ => 0) (fun _ => φ) := by
  let g := fun x : ℝ × ℝ => φ x.1 (c.path x.2)
  have hg : ContDiff ℝ ∞ g := h
  have ht : Continuous (fun z : (Unit × ℝ) × ℝ => (z.1.2,z.2)) :=
    continuous_fst.snd.prodMk continuous_snd
  refine ⟨?_,fun _ => contDiff_const,?_,continuous_const,hg.continuous.comp ht,
    ?_,(LocalizedBoundary.time_derivative hg).comp ht,?_,?_⟩
  · intro _ _ _
    simp [Planar.WallData.Wall.Balanced,Planar.WallData.Wall.restriction]
  · intro p
    exact hg.comp (contDiff_const.prodMk contDiff_id)
  · simp only [Planar.WallData.Wall.along,Planar.WallData.Wall.restriction,Function.comp_def,
      deriv_const']
    exact continuous_const
  · intro _ s
    exact (hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  · have hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => g (z.2,z.1)) :=
      hg.comp (contDiff_snd.prodMk contDiff_fst)
    exact (LocalizedBoundary.time_derivative hs).comp
      (continuous_snd.prodMk continuous_fst.snd)

/-- Physical weak equation u_t + D · ∇u - ν Δu = curl F with a prescribed
scalar boundary value. The product term is an actual L² vector field. -/
structure Solution (dom : Domain Ω Γ) (ν T : ℝ) (D F : ℝ → H Ω) (φ : ℝ → Plane → ℝ)
    (x : Scalar Ω) (w : ℝ → Scalar Ω) (W : ℝ → H Ω) : Prop where
  initial : w 0 = x
  continuous : ContinuousOn w (Icc 0 T)
  dissipation : MemLp W 2 (volume.restrict (Icc (0:ℝ) T))
  trace : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), HasTrace dom (φ t) (w t) (W t)
  equation : ∃ B : ℝ → H Ω, MemLp B 2 (volume.restrict (Icc (0:ℝ) T)) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), Product (w t) (D t) (B t)) ∧
    WeakFlux T w (fun t => B t - ν • W t + turnField Ω (F t))

private theorem trace_mem {e : Fields Ω} (h : Fields.Valid dom e T) (hd : MemLp D 2 τ) :
    MemLp (fun t => e.M t (D t)) 2 τ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.mult
  have hm : AEStronglyMeasurable e.M τ := h.mult.aestronglyMeasurable measurableSet_Icc
  have hc : Continuous (fun p : (H Ω →L[ℝ] H Ω) × H Ω => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine hd.of_le_mul (c := C) (hc.comp_aestronglyMeasurable
    (hm.prodMk hd.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ((e.M t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _))

theorem exists_solution (hν : 0 < ν) (hT : 0 < T) (hd : Admissible T D)
    (hφ : SmoothTrace c φ) (hf : MemLp F 2 τ) (x : Scalar Ω) :
    ∃ w W, Solution dom ν T D F φ x w W := by
  obtain ⟨d,hd'⟩ := (hφ.controls T).lift
  let e := d.fields dom ()
  have hv : Fields.Valid dom e T := (d.family dom T).valid ()
  let P := fun t => e.M t (D t)
  have hP : MemLp P 2 τ := trace_mem hv (hd.regular.mem dom)
  let A := fun t => P t - ν • e.grad t - e.dt t + turnField Ω (F t)
  have hA : MemLp A 2 τ :=
    ((hP.sub ((continuous_mem hv.gradient).const_smul ν)).sub
      (continuous_mem hv.time)).add ((turnField Ω).comp_memLp' hf)
  obtain ⟨J,hJ,p,hp⟩ := heat_with_drift dom hν hT hd hA (x-e.g 0)
  let B := J - A + P
  refine ⟨p.z + e.g,p.G + e.grad,?_,p.continuous.add hv.value,
    p.dissipation.add (continuous_mem hv.gradient),?_,B,(hJ.sub hA).add hP,?_,?_⟩
  · rw [Pi.add_apply,p.initial,sub_add_cancel]
  · filter_upwards [p.gradient,ae_restrict_mem measurableSet_Icc] with t ht he
    apply (trace_iff dom (d.trace () t) ((hd' ()).scalar t he) _ _).mpr
    change DirichletGraph (p.z t + e.g t - e.g t) (p.G t + e.grad t - e.grad t)
    rwa [add_sub_cancel_right,add_sub_cancel_right]
  · filter_upwards [hp,ae_restrict_mem measurableSet_Icc] with t ht he
    filter_upwards [Lp.coeFn_add (J t-A t) (P t),ht,hv.mult_ae t he (D t),
      Lp.coeFn_add (p.z t) (e.g t)] with y h₁ h₂ h₃ h₄
    change ((J t - A t + P t : H Ω) y) = (p.z t + e.g t : Scalar Ω) y • D t y
    rw [h₁,Pi.add_apply,h₂,show P t = e.M t (D t) from rfl,h₃,h₄,Pi.add_apply,add_smul]
  · have hw := flux_add p.equation hv.derivative (hJ.sub (p.dissipation.const_smul ν))
      (continuous_mem hv.time)
    apply hw.congr_flux
    filter_upwards with t
    simp only [B,A,Pi.add_apply,Pi.sub_apply,smul_add]
    abel

end SingleControl.DriftCompare
