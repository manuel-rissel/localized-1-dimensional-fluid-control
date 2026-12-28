module
public import SingleControl.JointWallRun

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Restart on an uncontrolled interval, with the original force -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


theorem free_acts (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (hd : 0 < d) (h : Gap 1 d (fun t => F (a+t)) x q) :
    Acts dom c Y φ a (a+d) F 0 x q := by
  intro U hU hx
  obtain ⟨M,l,f,g,v,hf,hg,hu⟩ := hU a d le_rfl hd le_rfl
  rw [hx] at hu
  have h₀ : ∀ᵐ t ∂time d, (0 : ℝ → ℝ) (a+t) • Y = 0 :=
    Eventually.of_forall fun _ => zero_smul _ _
  have h₁ : ∀ᵐ t ∂time d, wallSignal dom c d g t = 0 := by
    filter_upwards [hg,wallSignal_ae dom g] with t ht ht'
    have hz : g t = 0 := by
      apply Lp.ext
      filter_upwards [ht,Lp.coeFn_zero ℝ 2 (Cone.Inlet.ds c)] with y hy hy'
      rw [hy,hy',Pi.zero_apply,zero_mul,Pi.zero_apply]
    exact ht'.trans (by rw [hz,map_zero])
  have he := (hu.smoothing dom zero_lt_one le_rfl hd.le le_rfl h₀ h₁).1 d
    (right_mem_Ioc.mpr hd)
  obtain ⟨u,hu',_⟩ := hu.free_prefix hd.le le_rfl h₀ h₁
  obtain ⟨w,hw⟩ := energy_force u hf
  have hq : Gap 1 d (fun t => F (a+t)) x (curl Ω (strongValue Ω (U (a+d)))) :=
    ⟨w,_,by rw [hw,hu']; exact he,rfl⟩
  rw [h.unique hq dom zero_lt_one hd ((Lp.memLp f).ae_eq hf)]
  change U (a+d) = val Ω (reconstruction dom.curl_bijective _)
  rw [reconstruction_curl]
  exact he.symm

theorem initial_acts (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (ha : 0 < a) (h : Gap 1 a F x q) :
    Acts dom c Y φ 0 a F 0 x q := by
  have h' := free_acts dom c Y φ (F := F) (a := 0) ha (x := x) (q := q)
    (by simpa only [zero_add] using h)
  rwa [zero_add] at h'

theorem Acts.force (h : Acts dom c Y φ a b F α x q) {G : ℝ → H Ω}
    (ha : 0 ≤ a) (hb : b ≤ T) (hfg : F =ᵐ[time T] G) :
    Acts dom c Y φ a b G α x q := by
  intro U hU
  apply h U
  intro s D hs hd he
  obtain ⟨M,l,f,g,v,hf,hg,hu⟩ := hU s D hs hd he
  exact ⟨M,l,f,g,v,hf.trans (shift_ae (ha.trans hs) (he.trans hb) hfg.symm),hg,hu⟩

end SingleControl.JointWall
