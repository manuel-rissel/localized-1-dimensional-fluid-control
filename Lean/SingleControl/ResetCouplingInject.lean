module
public import SingleControl.ResetCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Composition of the actual free and wall equations with spatial updates -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Set E} {L : E →ₗ[ℝ] Scalar Ω} {dom : Domain Ω Γ}


/-- A single common choice for all data and targets. The local clock of the
vorticity equation is zero at d-r². The final map acts instantaneously at d. -/
structure Auxiliary (dom : Domain Ω Γ) (ψ : Plane → ℝ)
    (P : Set (Data Ω T)) (W : Set E) (L : E →ₗ[ℝ] Scalar Ω) (a d η ζ r : ℝ) where
  radius : 0 < r
  stop : d ≤ T
  θ : ℝ
  tolerance : 0 < θ
  α : E →ₗ[ℝ] (ℝ → ℝ)
  smooth : ∀ y, ContDiff ℝ ∞ (α y)
  joint : ∀ k, Continuous fun p : E × ℝ => iteratedDeriv k (α p.1) p.2
  support : ∃ C : Set ℝ, IsCompact C ∧ C ⊆ Ioo 0 (r^2) ∧ ∀ y, tsupport (α y) ⊆ C
  primitive : ∀ y ∈ W, ∀ t ∈ Icc 0 (r^2), |∫ s in (0:ℝ)..t, α y s| < η
  pre : Preparation dom a (d-r^2) θ P
  f : Plane → Plane
  forward : f ∈ Hamilton.motions Ω
  g : Plane → Plane
  backward : g ∈ Hamilton.motions Ω
  left : Function.LeftInverse g f
  right : Function.RightInverse g f
  area : MeasurePreserving g (volume.restrict Ω) (volume.restrict Ω)
  trace : ∀ p ∈ P, ∀ y ∈ W, ∀ x, pre.ends p x → ∃ z G,
    Vorticity dom (r^2) x (fun t => p.2 (d-r^2+t)) (fun t u => α y t*ψ u) z G ∧
    ∀ x' : Scalar Ω, ‖x'-z (r^2)‖ ≤ θ →
      ‖val Ω (reconstruction dom.curl_bijective (Grid.pull area x'-L y))‖ < ζ

theorem prepare_injection (dom : Domain Ω Γ)
    (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x)
    (hm : ∃ x ∈ frontier Ω, ψ x ≠ 0) (ha : 0 < a) (hd : d ∈ Ioc a T)
    (hc : IsCompact P) (hL : Regular L) (hW : IsCompact W) (he : 0 < η) (hz : 0 < ζ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Nonempty (Auxiliary dom ψ P W L a d η ζ r) := by
  have hu := (hc.image continuous_snd).image (initialDrive_continuous hd.2)
  obtain ⟨θ,hθ,ht⟩ := simultaneous_injection dom hψ hn hm (ha.trans hd.1) hu hL hW he hz
  have hsq : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r^2) (𝓝 0) (𝓝 ((0:ℝ)^2)) :=
      (continuous_id.pow 2 : Continuous (fun r : ℝ => r^2)).tendsto _
    rw [zero_pow (by norm_num : (2:ℕ) ≠ 0)] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [ht,hsq.eventually (gt_mem_nhds (sub_pos.mpr hd.1))] with r hr hr'
  obtain ⟨hp,_,α,hs,hj,hk,hb,f,hf,g,hg,hl,hr,hg',h⟩ := hr
  have hab : a < d-r^2 := lt_sub_comm.mp hr'
  obtain ⟨u⟩ := prepare dom ha hab ((sub_le_self _ (sq_nonneg _)).trans hd.2) hc hθ
  refine ⟨hp,hd.2,θ,hθ,α,hs,hj,hk,hb,u,f,hf,g,hg,hl,hr,hg',?_⟩
  intro p hp y hy x hx
  obtain ⟨z,G,hz,hx'⟩ := h y hy (u.small p hp x hx).le _
    (mem_image_of_mem _ (mem_image_of_mem Prod.snd hp))
  exact ⟨z,G,hz.force (finalDrive_ae hd.2 p.2 (ha.trans hab).le),hx'⟩

end SingleControl.Injection
