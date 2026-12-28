module
public import Planar.WallData.Solution
public import SingleControl.AppendixWallPassive

/-! # Physical wall solutions for a harmonic stream and arbitrary scalar trace -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

open Planar.WallData
variable {Ω Γ : Set Plane} {g : ℝ → Plane → ℝ} {a : ℝ → ℝ} {T : ℝ}

private theorem scaled {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Plane → E}
    (hu : ContDiff ℝ ∞ u) (α : ℝ) :
    fderiv ℝ (α • u) = α • fderiv ℝ u := by
  funext x
  exact ((hu.differentiable (by simp) x).hasFDerivAt.const_smul α).fderiv

theorem smooth_slice (hg : ContDiff ℝ ∞ (Function.uncurry g)) (t : ℝ) :
    ContDiff ℝ ∞ (g t) := hg.comp ((contDiff_const (c := t)).prodMk contDiff_id)

theorem smooth_space (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    Continuous (fun z : ℝ × Plane => fderiv ℝ (g z.1) z.2) := by
  let e := ContinuousLinearMap.inr ℝ ℝ Plane
  have hc : Continuous (fun z : ℝ × Plane => (fderiv ℝ (Function.uncurry g) z).comp e) :=
    (hg.continuous_fderiv (by simp)).clm_comp continuous_const
  apply hc.congr
  rintro ⟨t,x⟩
  have he : HasFDerivAt (fun y : Plane => (t,y)) e x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id _)
  exact ((hg.differentiable (by simp) (t,x)).hasFDerivAt.comp x he).fderiv.symm

theorem smooth_time (hg : ContDiff ℝ ∞ (Function.uncurry g)) (t : ℝ) (x : Plane) :
    HasDerivAt (fun r => g r x) (fderiv ℝ (Function.uncurry g) (t,x) (1,0)) t := by
  have he := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have hd := (hg.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t he
  exact hd

def data (s : Switched.Stream) (ha : Continuous a) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    Data Unit where
  a _ t := a t • s.ψ
  g _ := g
  g' _ t x := fderiv ℝ (Function.uncurry g) (t,x) (1,0)
  smooth _ _ := contDiff_const.smul s.smooth
  trace _ := smooth_slice hg
  dtime _ := smooth_time hg
  first := by
    simp_rw [scaled s.smooth,Pi.smul_apply]
    exact (ha.comp (continuous_snd.comp continuous_fst)).smul
      ((s.smooth.continuous_fderiv (by simp)).comp continuous_snd)
  second := by
    simp_rw [scaled s.smooth,scaled (s.smooth.fderiv_right (m := ∞) (by simp)),Pi.smul_apply]
    exact (ha.comp (continuous_snd.comp continuous_fst)).smul
      (((s.smooth.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).comp continuous_snd)
  value := hg.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  space := (smooth_space hg).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  time := ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

def normalSignal (dom : Domain Ω Γ) (s : Switched.Stream) (a : ℝ → ℝ) (t : ℝ) :=
  normal dom (a t • s.ψ)

theorem smooth_solution (dom : Domain Ω Γ) (s : Switched.Stream)
    (ha : Continuous a) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hT : 0 < T)
    {F : ℝ → H Ω} (hf : MemLp F 2 (time T)) (x : Scalar Ω) :
    ∃ z D u, Planar.WallData.Solution dom 1 T F (normalSignal dom s a) g x z D u ∧
      ∀ w E v, Planar.WallData.Solution dom 1 T F (normalSignal dom s a) g x w E v →
        EqOn z w (Icc 0 T) ∧ D =ᵐ[time T] E ∧ EqOn u v (Icc 0 T) := by
  have h : (data s ha hg).Realizes dom () T (normalSignal dom s a) g :=
    ⟨fun _ _ => fun _ _ => rfl,fun _ _ => fun _ _ => rfl⟩
  obtain ⟨z,D,u,q⟩ := h.exists_solution one_pos hT hf x
  exact ⟨z,D,u,q,fun _ _ _ q' => h.unique one_pos hT.le q q'⟩

theorem scaled_jet (dom : Domain Ω Γ) (s : Switched.Stream)
    {u : H1 Ω} (hu : ⇑(u.val 0) =ᵐ[volume.restrict Ω] (fun x => vector (Extension.field s.ψ x)))
    (b : ℝ) : Prescribed dom (normal dom (b • s.ψ)) (b • u) := by
  let hd : ContDiff ℝ ∞ (b • s.ψ) := contDiff_const.smul s.smooth
  refine ⟨_,hd,fun _ _ => rfl,?_⟩
  have he : b • u.val 0 = (jet dom hd).val 0 := by
    apply Lp.ext
    filter_upwards [hu,Lp.coeFn_smul b (u.val 0),jet_value dom hd] with x hx h₁ h₂
    rw [h₁,Pi.smul_apply,hx,h₂]
    ext i
    fin_cases i <;> simp [stream,Spatial.gradient,scaled s.smooth,vector,Extension.field]
  change b • u.val 0 - _ ∈ Solenoidal Ω
  rw [he,sub_self]
  exact (Solenoidal Ω).zero_mem

theorem physical_velocity (dom : Domain Ω Γ) (s : Switched.Stream)
    {v : H1 Ω} (hv : ⇑(v.val 0) =ᵐ[volume.restrict Ω] (fun x => vector (Extension.field s.ψ x)))
    (hc : curlJet Ω v.val = 0) {x : Scalar Ω} {z : ℝ → Scalar Ω} {D F : ℝ → H Ω}
    {u : ℝ → H1 Ω} (r : Planar.WallData.Solution dom 1 T F (normalSignal dom s a) g x z D u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (u t).val 0 = recover dom (z t) + a t • v.val 0 := by
  have he := reconstruct (r.normal t ht) (scaled_jet dom s hv (a t)) (by
    rw [Submodule.coe_smul,map_smul,hc,smul_zero])
  rw [he,(isCurl_iff _ _).mp (r.curl _ ht),add_comm]
  rfl

end SingleControl.AppendixWall
