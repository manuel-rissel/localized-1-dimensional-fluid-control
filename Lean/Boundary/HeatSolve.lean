module
public import Boundary.HeatPath
public import Boundary.HeatBounds
public import Boundary.HeatLimit

/-!
# Existence of the forced Dirichlet heat flow

The modal bounds give a square-integrable gradient. Its pairing with
each eigenfunction gradient recovers the diffusion term. The scalar
continuity theorem then supplies the initial trace and the equation
at every time.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {κ T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem Domain.heat (h : Domain Ω Γ) (hk : 0 < κ) (hT : 0 < T)
    (x : Scalar Ω) (F : ℝ → H Ω) (hf : MemLp F 2 τ) : Nonempty (HeatPath κ T x F) := by
  obtain ⟨m⟩ := dirichlet_modes h.isOpen h.bounded
  obtain ⟨c,B,hc,he,hb,hd⟩ := heat_bounds m hT hk x F hf
  obtain ⟨w,G,hG,hg,hw⟩ := heat_limit m c B hc hb hd
  let A (s : ℝ) := F s - κ • G s
  have ha : MemLp A 2 τ := hf.sub (hG.const_smul κ)
  have hm (i : m.ι) : ∀ᵐ t ∂τ, ⟪m.e i,w t⟫_ℝ =
      ⟪m.e i,x⟫_ℝ + ∫ r in (0:ℝ)..t, ⟪m.G i,A r⟫_ℝ := by
    filter_upwards [hw i,ae_restrict_mem measurableSet_Icc] with t hw' ht
    rw [hw',he i t ht]
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    have sub : Ioc (0:ℝ) t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hg,
      ae_restrict_of_ae_restrict_of_subset sub (hw i)] with r hr hr'
    unfold A
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm (G r) (m.G i),
      m.gradient_pairing hr i,real_inner_comm (m.e i) (w r),hr',mul_assoc]
  obtain ⟨z,hz,h₀,hwz,hmodes,_⟩ := scalar_continuity m h.isOpen x w G A hT.le hG ha hg hm
  refine ⟨⟨z,G,h₀,hz,?_,hG,?_⟩⟩
  · filter_upwards [hwz,hg] with t ht ht'
    rwa [ht]
  · apply weakFlux_of_modes m z A ha
    intro t ht i
    rw [h₀]
    exact hmodes t ht i

end LocalizedBoundary
