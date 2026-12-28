module
public import SingleControl.SignedPatch
public import Boundary.LayerPotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identification of the added harmonic vector field -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


theorem zero_field (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (hb : ∀ x ∈ frontier Ω, ψ x = 0) (hh : ∀ x ∈ Ω, planarLap ψ x = 0) :
    EqOn (Extension.field ψ) 0 (closure Ω) := by
  obtain ⟨L,_,h⟩ := dom.layer_potential
  have hz (x) (hx : x ∈ Ω) : |planarLap ψ x| ≤ 0 := by rw [hh _ hx,abs_zero]
  have he : EqOn ψ 0 Ω := by
    intro x hx
    have ht := h 0 0 0 le_rfl le_rfl le_rfl ψ hψ hb hz (fun y hy _ => hz y hy) x hx
    simpa using ht
  have hi : EqOn (Extension.field ψ) 0 Ω := by
    intro x hx
    have he' : ψ =ᶠ[𝓝 x] (fun _ => (0:ℝ)) :=
      (dom.isOpen.eventually_mem hx).mono fun _ h => he h
    simp [Extension.field,he'.fderiv_eq]
  exact hi.closure (Extension.field_smooth hψ).continuous continuous_const

theorem harmonic_field (dom : Domain Ω Γ)
    {g f : Switched.Stream} {q : ℝ → ℝ} (hg : Weighted p (p.u+q) g)
    (hf : Weighted p p.u f) (hs : s.Harmonic Ω)
    (hw : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → s.ψ x = 0)
    (he : ∀ y ∈ Ioo 0 c.L, p.u y ^ 2 * q y = a * s.ψ (c.ξ y))
    (B : Extension.Flow (closure Ω) (-g.ψ)) (x) (hx : x ∈ closure Ω) :
    -B.Z x = Extension.field f.ψ x + a • Extension.field s.ψ x := by
  let w := (g.ψ - f.ψ) - a • s.ψ
  have h₁ : ContDiff ℝ ∞ (g.ψ-f.ψ) := g.smooth.sub f.smooth
  have h₂ : ContDiff ℝ ∞ (a • s.ψ) := s.smooth.const_smul a
  have hb : ∀ z ∈ frontier Ω, w z = 0 := by
    intro z hz
    by_cases hi : z ∈ c.ξ '' Ioo 0 c.L
    · obtain ⟨y,hy,rfl⟩ := hi
      simp only [w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hg.2.1 _ hy,hf.2.1 _ hy,
        Pi.add_apply,← he y hy]
      ring
    simp [w,hg.2.2 _ hz hi,hf.2.2 _ hz hi,hw z hz hi]
  have hl (z) (hz : z ∈ Ω) : planarLap w z = 0 := by
    unfold w
    rw [lap_difference h₁ h₂,lap_difference g.smooth f.smooth,lap_scale a s.smooth,
      planarLap,planarLap,planarLap,hg.1 z hz,hf.1 z hz,hs z hz]
    simp
  have hz := zero_field (ψ := w) dom (h₁.sub h₂) hb hl hx
  have hsub := ((g.smooth.differentiable (by simp) x).hasFDerivAt.sub
    (f.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  have hd := ((h₁.differentiable (by simp) x).hasFDerivAt.sub
    (h₂.differentiable (by simp) x).hasFDerivAt).fderiv
  have hs' := fderiv_const_smul (s.smooth.differentiable (by simp) x) a
  rw [B.agree x hx]
  have hx₁ := congrArg Prod.fst hz
  have hx₂ := congrArg Prod.snd hz
  simp only [w,Extension.field,hd,hsub,hs',smul_apply,sub_apply,smul_eq_mul,
    Pi.zero_apply,Prod.fst_zero,Prod.snd_zero] at hx₁ hx₂
  ext <;> simp [Extension.field,fderiv_neg] <;> linarith only [hx₁,hx₂]

theorem patch_field (dom : Domain Ω Γ) (hp : Patch dom p Y E)
    {g f : Switched.Stream} {q : ℝ → ℝ} (hg : Weighted p (p.u+q) g)
    (hf : Weighted p p.u f) (hs : s.Harmonic Ω)
    (hw : ∀ x ∈ frontier Ω, x ∉ E → s.ψ x = 0)
    (he : ∀ y ∈ Ioo 0 c.L, p.u y ^ 2 * q y = a * s.ψ (c.ξ y))
    (B : Extension.Flow (closure Ω) (-g.ψ)) (x) (hx : x ∈ closure Ω) :
    -B.Z x = Extension.field f.ψ x + a • Extension.field s.ψ x :=
  harmonic_field dom hg hf hs (fun y hy h => hw y hy (fun h' => h (hp.1 ⟨hy,h'⟩))) he B x hx

end SingleControl.Signed
