module

public import Planar.InteriorWindow
public import Boundary.Arc

/-! # Interior control with no boundary chart in the statement -/

@[expose] public noncomputable section
namespace Planar.Interior
open Set Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ ω : Set Plane}

/-- Energy trajectory on a stationary wall. The vanishing curl trace is
written as the Green identity with ambient tests, including tests crossing the wall. -/
structure InteriorFlow (Ω : Set Plane) (ν T : ℝ) (F : ℝ → H Ω) where
  U : ℝ → H Ω
  u : ℝ → H1 Ω
  ω : ℝ → Scalar Ω
  Dω : Fin 2 → ℝ → Scalar Ω
  continuous : ContinuousOn U (Icc 0 T)
  energy : MemLp u 2 (volume.restrict (Ioo 0 T))
  value : ∀ t ∈ Ioc 0 T, (u t).val 0 = U t
  curl : ∀ t ∈ Ioc 0 T, IsCurl (u t) (ω t)
  curl_continuous : ContinuousOn ω (Ioc 0 T)
  curl_energy : ∀ a : ℝ, 0 < a → ∀ i, MemLp (Dω i) 2 (volume.restrict (Ioo a T))
  momentum : Momentum ν T U u F
  tangent : ∀ t ∈ Icc 0 T, U t ∈ Solenoidal Ω
  wall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ (i : Fin 2) (q : Plane → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) q → HasCompactSupport q →
    (∫ x in Ω, ω t x * fderiv ℝ q x (axis i) + Dω i t x * q x) = 0

def Observes (W : H Ω) : Prop :=
  ∀ ν T Δ : ℝ, 0 < ν → 0 < Δ → Δ < T →
    ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 T)) →
    ∀ k : ℕ, ∀ L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k), ∀ v : X Ω,
    ∀ ε : ℝ, 0 < ε → ∃ α, Control T Δ α ∧
      ∃ s : InteriorFlow Ω ν T (load F W α), s.U 0 = x ∧
      ∃ y : X Ω, s.U T = val Ω y ∧ ‖y-v‖ < ε ∧ L y = L v

/-- The prescribed field for any allowed centre and radius. -/
theorem interior_physical (dom : Domain Ω Γ) (hsub : ω ⊆ Ω)
    {z : Plane} {a : ℝ} (ha : 0 < a) (hω : Shifts.disk z (3*a) ⊆ ω) :
    ∃ w : X Ω, (⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) ∧
      Observes (val Ω w) := by
  obtain ⟨c⟩ := dom.chart
  obtain ⟨w,hw,h⟩ := interior_window dom hsub (z := z) ha (fun _ hx => hω hx) c
  refine ⟨w,hw,?_⟩
  intro ν T Δ hν hd ht x hx F hf k L v ε hε
  obtain ⟨α,hα,y,⟨s,hs,hy⟩,he,hl⟩ := h ν T Δ hν hd ht x hx F hf k L v ε hε
  refine ⟨α,hα,⟨s.U,s.u,s.ω,s.Dω,s.continuous,s.energy,s.value,s.curl,
    s.curl_continuous,s.curl_energy,s.momentum,?_,?_⟩,hs,y,hy,he,hl⟩
  · exact fun t ht => (normalTrace_zero_iff c _).mp (s.normal t ht)
  · filter_upwards [s.vorticity] with t ht
    intro i q hq hk
    simpa using ht i q hq hk

/-- Any open control region supplies an admissible profile before the data are specified. -/
theorem interior_region (dom : Domain Ω Γ) (hsub : ω ⊆ Ω) (ho : IsOpen ω) (hn : ω.Nonempty) :
    ∃ z : Plane, ∃ a : ℝ, 0 < a ∧ Shifts.disk z (3*a) ⊆ ω ∧
      ∃ w : X Ω, (⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) ∧
        Observes (val Ω w) := by
  obtain ⟨z,hz⟩ := hn
  let e := Complex.equivRealProdCLM
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (ho.preimage e.continuous) (e.symm z)
    (by simpa only [mem_preimage,e.apply_symm_apply] using hz)
  have ha : 0 < r/3 := by positivity
  have hd : Shifts.disk z (3*(r/3)) ⊆ ω := by
    intro x hx
    have h := (Shifts.mem_disk (by positivity : 0 < 3*(r/3))).mp hx
    rw [show 3*(r/3) = r by ring] at h
    have hb' := hb (show e.symm x ∈ ball (e.symm z) r from h)
    simpa only [mem_preimage,e.apply_symm_apply] using hb'
  exact ⟨z,r/3,ha,hd,interior_physical dom hsub ha hd⟩

end Planar.Interior
