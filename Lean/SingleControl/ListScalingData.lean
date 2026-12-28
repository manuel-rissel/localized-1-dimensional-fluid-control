module
public import SingleControl.JointExtensionData
public import SingleControl.JointWallScaleDrive
import Mathlib.Tactic.FieldSimp

/-! # Time change for arbitrary finite lists of wall signals -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Scaling
open LocalizedBoundary LocalizedBoundary.Spatial Set MeasureTheory Filter
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {dom : Domain Ω Γ} {p : Densities c}
  {φ α : ℝ → ℝ} {Y : H Ω} {T ν K : ℝ} {l : VelocityInterpolation Ω K}


theorem clock (hν : 0 < ν) :
    Measure.QuasiMeasurePreserving (fun s : ℝ => ν*s) (time T) (time (ν*T)) := by
  apply (Measure.quasiMeasurePreserving_smul volume hν.ne').restrict
  exact fun _ h => ⟨mul_nonneg hν.le h.1,mul_le_mul_of_nonneg_left h.2 hν.le⟩

theorem faster {E : Type} [NormedAddCommGroup E] {g : ℝ → E}
    (hν : 0 < ν) (h : MemLp g 2 (time (ν*T))) : MemLp (fun t => g (ν*t)) 2 (time T) := by
  unfold time at *
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at h ⊢
  exact time_L2 hν h

theorem stretch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hν : 0 < ν) (a : Lp E 2 (time (ν*T))) :
    ∃ b : Lp E 2 (time T), ⇑b =ᵐ[time T] fun t => ν • a (ν*t) := by
  have hs := faster hν (Lp.memLp a)
  exact ⟨_,(hs.const_smul ν).coeFn_toLp⟩

theorem background {J : Set ℝ} {L : Type} [TopologicalSpace L] {A : L → ℝ → ℝ}
    (hν : 0 < ν) (hA : Cone.Background (ν*T) (ν*T) J A) :
    ∃ I, Cone.Background T T I (fun i => amplitude ν (A i)) := by
  have hc := hA.compact.image (continuous_id.div_const ν : Continuous (fun t : ℝ => t/ν))
  have hi : (fun t => t/ν) '' J ⊆ Ioo (T-T) T := by
    rintro _ ⟨t,ht,rfl⟩
    have h := hA.inner ht
    rw [sub_self] at h ⊢
    exact ⟨div_pos h.1 hν,(div_lt_iff₀' hν).mpr h.2⟩
  refine ⟨_,?_,hc,hi,fun i => amplitude_support hν (hA.common i),?_⟩
  · intro i
    have hs := amplitude_support hν (hA.common i)
    exact ⟨contDiff_const.mul ((hA.valid i).smooth.comp (contDiff_const.mul contDiff_id)),
      hc.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hi⟩
  intro n
  have h := (hA.joint n).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd) :
    Continuous (fun r : L × ℝ => (r.1,ν*r.2)))
  apply (continuous_const.mul (continuous_const.mul h) :
    Continuous (fun r : L × ℝ => ν * (ν^n * iteratedDeriv n (A r.1) (ν*r.2)))).congr
  rintro ⟨k,t⟩
  unfold amplitude
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul
    ((hA.valid k).smooth.of_le (by simp)) ν]
  rfl

theorem shrink {L : Type} [TopologicalSpace L] {A : L → ℝ → ℝ}
    (hν : 0 < ν) (hA : ∃ J, Cone.Background T T J A) :
    ∃ I, Cone.Background (ν*T) (ν*T) I (fun i => amplitude ν⁻¹ (A i)) := by
  obtain ⟨J,hJ⟩ := hA
  refine background (inv_pos.mpr hν) (J := J) ?_
  rwa [inv_mul_cancel_left₀ hν.ne']

theorem undo (hν : 0 < ν) (α : ℝ → ℝ) :
    amplitude ν (amplitude ν⁻¹ α) = α := by
  funext t
  simp only [amplitude,inv_mul_cancel_left₀ hν.ne',mul_inv_cancel_left₀ hν.ne']

theorem drive {f : Reset.Drive Ω T} {g : Reset.Drive Ω (ν*T)} (hν : 0 < ν)
    (hg : ⇑g =ᵐ[time (ν*T)] reduced ν f) :
    ⇑f =ᵐ[time T] fun s => ν^2 • g (ν*s) := by
  filter_upwards [(clock hν).ae hg] with s hs
  rw [hs,reduced,mul_div_cancel_left₀ _ hν.ne',smul_inv_smul₀ (pow_ne_zero _ hν.ne')]

theorem signal (hν : 0 < ν) (g : Signals c (ν*T)) :
    ∃ h : Signals c T, (⇑h =ᵐ[time T] fun s => ν • g (ν*s)) ∧
      ⇑(wallSignal dom c T h) =ᵐ[time T] fun s => ν • wallSignal dom c (ν*T) g (ν*s) := by
  refine (stretch (E := BoundaryData c) (T := T) hν g).elim ?_
  intro h hh
  refine ⟨h,hh,?_⟩
  filter_upwards [wallSignal_ae dom h,hh,(clock hν).ae (wallSignal_ae dom g)] with s ha hb hc
  exact ha.trans ((congrArg (insertion dom c) hb).trans ((map_smul (insertion dom c) ν _).trans
    (congrArg (ν • ·) hc.symm)))

end SingleControl.Reflection.Scaling
