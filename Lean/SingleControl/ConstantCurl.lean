module
public import SingleControl.WallControl

/-! # The constant-curl test from the reflection criterion

The interpolation part of (iii) suffices for (iv). The test works at every
positive viscosity and horizon, even with an arbitrarily short terminal window.
-/

@[expose] public noncomputable section
namespace SingleControl.Wall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ}

/-- The tangent solenoidal field with curl one, obtained by the inverse curl map. -/
def KOne (dom : Domain Ω Γ) : X Ω :=
  letI := Planar.WallData.finite dom
  reconstruction dom.curl_bijective (Lp.const 2 (volume.restrict Ω) (1 : ℝ))

theorem curl_KOne (dom : Domain Ω Γ) :
    ∀ᵐ x ∂volume.restrict Ω, curl Ω (KOne dom) x = 1 := by
  let := Planar.WallData.finite dom
  rw [KOne, curl_reconstruction]
  exact Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ)

theorem KOne_ne_zero (dom : Domain Ω Γ) : val Ω (KOne dom) ≠ 0 := by
  intro h
  have hz := val_injective dom.isOpen (h.trans (map_zero (val Ω)).symm)
  have he := curl_KOne dom
  rw [hz, map_zero] at he
  obtain ⟨x, _, hx, hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (dom.isOpen.measure_pos volume dom.nonempty).ne'
    (he.and (Lp.coeFn_zero ℝ 2 (volume.restrict Ω)))
  exact one_ne_zero (hx.symm.trans hx')

/-- Exact one-dimensional interpolation from rest proves the positive test in (iv). -/
theorem Controls.constant_curl_test {p : Densities c} {φ : ℝ → ℝ}
    (h : Controls p φ) (dom : Domain Ω Γ)
    {ν T b ζ : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hζ : 0 < ζ) :
    ∃ (α : ℝ → ℝ) (u : Motion p φ ν T 0 α),
      Admissible T b ζ α ∧ u.U 0 = 0 ∧
      ⟪u.U T, val Ω (KOne dom)⟫_ℝ = ‖val Ω (KOne dom)‖ ^ 2 ∧
      0 < ⟪u.U T, val Ω (KOne dom)⟫_ℝ := by
  let z := val Ω (KOne dom)
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let L := (ContinuousLinearMap.toSpanSingleton ℝ e).comp ((innerSL ℝ z).comp (val Ω))
  obtain ⟨y, ⟨α, ha, u, h₀, hT⟩, _, hL⟩ :=
    h ν T b 1 ζ hν hb ht one_pos hζ 0 (Solenoidal Ω).zero_mem 0 MemLp.zero 1 le_rfl L (KOne dom)
  have he : ⟪u.U T, z⟫_ℝ = ⟪z, z⟫_ℝ := by
    rw [hT, real_inner_comm]
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hL
    simpa [L, e, ContinuousLinearMap.comp_apply, innerSL_apply_apply, z] using hc
  exact ⟨α, u, ha, h₀, he.trans (real_inner_self_eq_norm_sq z),
    he.symm ▸ real_inner_self_pos.mpr (KOne_ne_zero dom)⟩

/-- Unconditional constant-curl test for the explicit inlet trace. -/
theorem standard_constant_curl (dom : Domain Ω Γ) (p : Densities c)
    {ν T b ζ : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hζ : 0 < ζ) :
    ∃ (α : ℝ → ℝ) (u : Motion p p.u ν T 0 α),
      Admissible T b ζ α ∧ u.U 0 = 0 ∧ 0 < ⟪u.U T, val Ω (KOne dom)⟫_ℝ := by
  obtain ⟨α, u, ha, h₀, _, hp⟩ :=
    (theorem_2_2 Ω Γ dom c p).constant_curl_test dom hν hb ht hζ
  exact ⟨α, u, ha, h₀, hp⟩

end SingleControl.Wall
