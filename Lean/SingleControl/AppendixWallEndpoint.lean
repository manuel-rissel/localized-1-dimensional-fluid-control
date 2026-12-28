module
public import SingleControl.AppendixWallUniform
public import SingleControl.PulseVariableTerminal

/-! # Existence and continuity of endpoints of effective velocity equations -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {L δ K T b x y M : ℝ} {Ω A E Γ : Set Plane} {m : ℕ}
  {f : Frame L} {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ}
  {S : Type} [TopologicalSpace S] {F : S → Load Ω T} {I : S → Inputs Ω T}
  {l : VelocityInterpolation Ω K} {w : S → V Ω T} {U : S → ℝ → H Ω}

private theorem evaluation {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : S → E →L[ℝ] F}
    (h : Continuous B) (x : E) : Continuous (fun k => B k x) :=
  h.clm_apply continuous_const

theorem state_continuous (dom : Domain Ω Γ) (hi : Inputs.Family I)
    (ha : ∀ k, (I k).Admissible b M) (hf : Continuous F)
    (hp : ∀ k, Path l 1 (I k).x (w k) (F k + (I k).B (w k)) (U k))
    {t : ℝ} (ht : t ∈ Icc 0 T) : Continuous (fun k => U k t) := by
  apply continuous_iff_continuousAt.mpr
  intro j
  let G := fun k => F j + (I j).B (w j) - (I k).B (w j)
  have hc : Continuous G := continuous_const.sub (evaluation (B := fun k => (I k).B) hi.drift (w j))
  let d := Cone.Rough.δ dom 1
  have hd : 0 < d := δ_pos dom one_pos
  let C := Real.exp (2/d*M^2*T + 4*K^2/1 * ‖w j‖^2)
  let B := fun k => C * (‖(I k).x - (I j).x‖^2 + 2/d * ‖F k-G k‖^2)
  have hb : Continuous B := continuous_const.mul
    (((hi.initial.sub continuous_const).norm.pow 2).add
      (continuous_const.mul ((hf.sub hc).norm.pow 2)))
  have h₀ : B j = 0 := by simp [B,G]
  have hle (k) : ‖U k t - U j t‖^2 ≤ B k := by
    have hj : Path l 1 (I j).x (w j) (G k + (I k).B (w j)) (U j) := by
      rw [show G k + (I k).B (w j) = _ from sub_add_cancel _ _]
      exact hp j
    have hn : 0 ≤ ∫ r in (0:ℝ)..t, ‖w k r - w j r‖^2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
    exact (le_add_of_nonneg_right (mul_nonneg hd.le hn)).trans
      ((hp k).compare hj dom one_pos (ha k).bounded t ht)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun k => Real.sqrt (B k)) (𝓝 j) (𝓝 0) := by
    simpa only [h₀,Real.sqrt_zero] using hb.sqrt.tendsto j
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => Real.le_sqrt_of_sq_le (hle k)) hlim

private theorem endpoint_of_path (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hi : Inputs.Family I) (ha : ∀ k, (I k).Admissible b M) (hf : Continuous F)
    (hb : 0 < b) (ht : b < T) (hoff : ∀ k w, BodyOnly b (F k + (I k).B w) (I k).body)
    (hp : ∀ k, Path l 1 (I k).x (w k) (F k + (I k).B (w k)) (U k)) :
    ∃ z : S → X Ω, Continuous z ∧ ∀ k, val Ω (z k) = U k T := by
  obtain ⟨t,h⟩ := nonempty_Ioo.mpr ht
  obtain ⟨Z,hZ⟩ := variable_terminal_map dom l hb h
  have hj : t ∈ Icc 0 T := ⟨(hb.trans h.1).le,h.2.le⟩
  let P := fun k => (⟨U k t,(hp k).tangent _ hj⟩ : Solenoidal Ω)
  have hc : Continuous P := (state_continuous dom hi ha hf hp hj).subtype_mk _
  have hC : Continuous (fun k => ((P k,(I k).body) : Reset.Data Ω T)) := hc.prodMk hi.body
  refine ⟨_,Z.continuous.comp hC,fun k => ?_⟩
  exact hZ (I k).body (w k) (U k) (path_final (hp k) hb.le (hoff k _)) (Ioo_subset_Icc_self h)

private theorem pointwise {S A B : Type} {F : S → A → B → Prop}
    (h : ∀ k, ∃ w U, F k w U) : ∃ (w : S → A) (U : S → B), ∀ k, F k (w k) (U k) := by
  choose w U H using h
  exact ⟨w,U,H⟩

theorem continuous_endpoint (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hi : Inputs.Family I) (ha : ∀ k, (I k).Admissible b M) (hf : Continuous F)
    (hb : 0 < b) (ht : b < T) (hoff : ∀ k w, BodyOnly b (F k + (I k).B w) (I k).body) :
    ∃ z : S → X Ω, Continuous z ∧ ∀ k, ∃ w U,
      Path l 1 (I k).x w (F k + (I k).B w) U ∧ val Ω (z k) = U T := by
  have hq (k : S) : ∃ w : V Ω T, ∃ U : ℝ → H Ω, Path l 1 (I k).x w (F k + (I k).B w) U :=
    exists_path dom one_pos (hb.trans ht) l (ha k).initial (ha k).bounded (F k)
  refine (@pointwise S (V Ω T) (ℝ → H Ω) (fun k w U => Path l 1 (I k).x w (F k + (I k).B w) U) hq).elim ?_
  intro w h₁
  refine h₁.elim ?_
  intro U hp
  refine (endpoint_of_path (w := w) (U := U) dom l hi ha hf hb ht hoff hp).elim ?_
  intro z H
  exact ⟨z,H.1,fun k => ⟨w k,U k,hp k,H.2 k⟩⟩

end SingleControl.AppendixWall
