module
public import Boundary.HarmonicStream

/-!
# The harmonic pair with the prescribed average

The potential of the steady velocity forces the mean stream to be
harmonic by symmetry of mixed derivatives. A single harmonic replacement
for the first stream suffices. Subtraction then fixes both the second
flux and the average on the whole domain.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter Spatial
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

namespace Switched.Stream

/-- Harmonic lift of the normal component of a wall profile. -/
structure Realizes (s : Switched.Stream) (c : Chart Ω Γ) (P : ℝ → ℝ × ℝ) : Prop where
  harmonic : s.Harmonic Ω
  flux : ∀ y ∈ Ioo (0:ℝ) 5, Transit.dot (c.n y 0,c.n y 1)
    (Extension.field s.ψ (c.ξ y)) = (P y).1 / c.rate y
  outer : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo (0:ℝ) 5 →
    ∀ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ → gradient ρ x ≠ 0 →
      (∀ᶠ z in 𝓝 x, z ∈ Ω ↔ ρ z < 0) → fderiv ℝ ρ x (Extension.field s.ψ x) = 0

theorem Realizes.inlet_flux {s : Switched.Stream} (h : s.Realizes c GatePair.P₁)
    (y : ℝ) (hy : y ∈ Ioc (1:ℝ) 2) :
    Transit.dot (c.n y 0,c.n y 1) (Extension.field s.ψ (c.ξ y)) = -inlet c y := by
  have hy0 : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hg := GatePair.g_off y (by intro h; linarith [h.1,hy.2])
  rw [h.flux _ hy0]
  simp [GatePair.P₁,hg,inlet,c.rate_inlet y ⟨hy.1.le,hy.2⟩,neg_div]

omit spatialPair in
theorem harmonic_second {s m : Switched.Stream} (hs : s.Harmonic Ω) (hm : m.Harmonic Ω) :
    (s.second m).Harmonic Ω := by
  intro x hx
  have h₁ : fderiv ℝ (s.second m).ψ = (4:ℝ) • (fderiv ℝ s.ψ - fderiv ℝ m.ψ) := by
    funext z
    exact (((s.smooth.differentiable (by simp) z).hasFDerivAt.sub
      (m.smooth.differentiable (by simp) z).hasFDerivAt).const_smul (4:ℝ)).fderiv
  have h₂ := (((s.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.sub
    ((m.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt).const_smul (4:ℝ)
  rw [h₁,h₂.fderiv]
  simp only [smul_apply,sub_apply,smul_eq_mul]
  linarith only [hs x hx,hm x hx]

end Switched.Stream

namespace PotentialData
variable (d : PotentialData c)

def meanStream : Switched.Stream := ⟨d.stream,d.smooth⟩

theorem harmonic : d.meanStream.Harmonic Ω := by
  have hC : ContDiffOn ℝ (1+1 : WithTop ℕ∞) d.potential Ω := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen d.dom.isOpen]
    refine ⟨fun x hx => (d.grad x (subset_closure hx)).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hd : ContDiff ℝ 1 (fun z => Transit.dot (Extension.field d.stream z)) := by
      have h := Extension.field_smooth d.smooth
      exact ((h.fst.smul contDiff_const).add (h.snd.smul contDiff_const)).of_le (by simp)
    exact hd.contDiffOn.congr (fun z hz => (d.grad z (subset_closure hz)).fderiv)
  intro x hx
  have hc := hC.contDiffAt (d.dom.isOpen.mem_nhds hx)
  have hs := hc.isSymmSndFDerivAt (by norm_num) (1,0) (0,1)
  have h₁ : (fun z => fderiv ℝ d.potential z (1,0)) =ᶠ[𝓝 x]
      -(fun z => fderiv ℝ d.stream z (0,1)) := by
    filter_upwards [d.dom.isOpen.eventually_mem hx] with z hz
    simp [(d.grad z (subset_closure hz)).fderiv,Transit.dot,Extension.field]
  have h₂ : (fun z => fderiv ℝ d.potential z (0,1)) =ᶠ[𝓝 x]
      (fun z => fderiv ℝ d.stream z (1,0)) := by
    filter_upwards [d.dom.isOpen.eventually_mem hx] with z hz
    simp [(d.grad z (subset_closure hz)).fderiv,Transit.dot,Extension.field]
  have he := congrArg (fun A : Plane →L[ℝ] ℝ => A (0,1)) (h₁.fderiv_eq (𝕜 := ℝ))
  have hf := congrArg (fun A : Plane →L[ℝ] ℝ => A (1,0)) (h₂.fderiv_eq (𝕜 := ℝ))
  have hP := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hS := (d.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  simp [fderiv_neg,fderiv_clm_apply hP (differentiableAt_const _),
    fderiv_clm_apply hS (differentiableAt_const _)] at he hf
  dsimp [meanStream]
  linarith only [he,hf,hs]

theorem outer_tangent (x : Plane) (hx : x ∈ frontier Ω) (ho : x ∉ c.ξ '' Ioo (0:ℝ) 5)
    (ρ : Plane → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hn : gradient ρ x ≠ 0)
    (hsign : ∀ᶠ z in 𝓝 x, z ∈ Ω ↔ ρ z < 0) :
    fderiv ℝ ρ x (Extension.field d.meanStream.ψ x) = 0 := by
  let k : Switched.Stream := ⟨fun _ => d.stream (c.ξ 1),contDiff_const⟩
  have hs : c.ξ '' Icc (1:ℝ) 4 ⊆ c.ξ '' Ioo (0:ℝ) 5 :=
    image_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
  have he : ∀ᶠ z in 𝓝 x, z ∈ frontier Ω → d.meanStream.ψ z = k.ψ z := by
    filter_upwards [c.compact_subarc.isClosed.isOpen_compl.eventually_mem (mt (@hs x) ho)]
      with z hz h
    exact d.outer z h (fun hm => hz (image_mono Ioo_subset_Icc_self hm))
  rw [Switched.Stream.normal_eq_near hx he hρ hn hsign]
  simp [k,Extension.field]
  exact map_zero _

/-- Both harmonic lifts with the exact combination used in switching. -/
theorem harmonic_pair
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hD : SmoothDirichlet Ω) :
    ∃ s : Switched.Stream, s.Realizes c GatePair.P₁ ∧
      (s.second d.meanStream).Realizes c GatePair.P₂ := by
  obtain ⟨s,hs,h,ho⟩ := c.harmonic_profile_stream ht hD
    GatePair.P₁_smooth GatePair.P₁_localized GatePair.P₁_flux
  refine ⟨s,⟨hs,h,ho⟩,Switched.Stream.harmonic_second hs d.harmonic,?_,?_⟩
  · intro y hy
    have he := d.normal_flux y hy
    change c.rate y * Transit.dot (c.n y 0,c.n y 1) (Extension.field d.meanStream.ψ (c.ξ y)) = _ at he
    rw [s.average d.meanStream,map_sub,map_smul,h y hy,smul_eq_mul] at he
    apply (eq_div_iff (c.rate_pos y).ne').mpr
    have hl : c.rate y * ((GatePair.P₁ y).1 / c.rate y) = (GatePair.P₁ y).1 :=
      mul_div_cancel₀ _ (c.rate_pos y).ne'
    linarith only [he,hl]
  intro x hx hoff ρ hρ hn hsign
  have he := d.outer_tangent x hx hoff ρ hρ hn hsign
  rw [s.average d.meanStream,map_sub,map_smul,ho x hx hoff ρ hρ hn hsign,smul_eq_mul] at he
  linarith only [he]

end PotentialData
end LocalizedBoundary
