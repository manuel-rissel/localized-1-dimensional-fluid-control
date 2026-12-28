module

public import SingleControl.PulseCompact
public import Boundary.SpectralDirichlet
import Mathlib.Tactic.Positivity

/-!
# Strong velocity and weak vorticity convergence

A velocity bound, a spacetime L² curl bound, and bounded variation
of each fixed pairing in the dual energy space imply the two
convergences on a common subsequence.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

set_option maxHeartbeats 3000000

variable {Ω Γ : Set Plane} {T B M : ℝ} {μ : Measure ℝ}

theorem recover_time (dom : Domain Ω Γ) (u : Lp (X Ω) 2 μ) :
    (recover dom).compLpL 2 μ ((curl Ω).compLpL 2 μ u) = (val Ω).compLpL 2 μ u := by
  apply Lp.ext
  filter_upwards [(recover dom).coeFn_compLpL ((curl Ω).compLpL 2 μ u),
    (curl Ω).coeFn_compLpL u,(val Ω).coeFn_compLpL u] with t ht hc hv
  rw [ht,hc,hv]
  change val Ω (reconstruction dom.curl_bijective (curl Ω (u t))) = _
  rw [reconstruction_curl]

local notation "μT" => (volume.restrict (Icc 0 T))

theorem curl_compact (dom : Domain Ω Γ) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (z : ℕ → Lp (Scalar Ω) 2 μT) (Z : ℕ → ℝ → Scalar Ω)
    (hb : ∀ n, ‖z n‖ ≤ M) (hu : ∀ n, z n =ᵐ[μT] Z n)
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ B)
    (hv : ∀ w : Scalar Ω, ∃ V : ℝ, 0 ≤ V ∧ ∀ n,
      Variation T V (fun t => ⟪recover dom (Z n t),recover dom w⟫_ℝ)) :
    ∃ (φ : ℕ → ℕ) (w : Lp (Scalar Ω) 2 μT), StrictMono φ ∧
      Tendsto (fun n => (recover dom).compLpL 2 μT (z (φ n))) atTop
        (𝓝 ((recover dom).compLpL 2 μT w)) ∧ ‖w‖ ≤ M ∧
      ∀ L : Lp (Scalar Ω) 2 μT →L[ℝ] ℝ, Tendsto (fun n => L (z (φ n))) atTop (𝓝 (L w)) := by
  let R := (reconstruction dom.curl_bijective).toContinuousLinearMap
  let u n := R.compLpL 2 μT (z n)
  have he (n : ℕ) : (curl Ω).compLpL 2 μT (u n) = z n := by
    apply Lp.ext
    filter_upwards [(curl Ω).coeFn_compLpL (u n),R.coeFn_compLpL (z n)] with t ht hr
    rw [ht,show u n t = R (z n t) from hr]
    exact curl_reconstruction dom.curl_bijective _
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  have hr (n : ℕ) : ∀ᵐ t ∂μT, val Ω (u n t) = recover dom (Z n t) := by
    filter_upwards [R.coeFn_compLpL (z n),hu n] with t hr hz
    rw [show u n t = R (z n t) from hr,hz]
    rfl
  have hmode (i : m.ι) : ∃ V : ℝ, 0 ≤ V ∧ ∀ n,
      Variation T V (fun t => ⟪recover dom (Z n t),(m.velocity i).val⟫_ℝ) := by
    have h := hv ((-√(m.l i)) • m.e i)
    have hk : recover dom ((-√(m.l i)) • m.e i) = (m.velocity i).val :=
      m.velocity_curl dom.isOpen (h2_of_smooth dom.isOpen dom.bounded dom.smooth)
        dom.curl_bijective i
    rwa [hk] at h
  obtain ⟨φ,v,hφ,ht,hm,hw⟩ := velocity_compact dom m hT hB u
    (fun n t => recover dom (Z n t)) (fun n => by rw [he]; exact hb n) hr hs hmode
  refine ⟨φ,(curl Ω).compLpL 2 μT v,hφ,?_,hm,?_⟩
  · rw [recover_time]
    have hh (n : ℕ) : (recover dom).compLpL 2 μT (z n) = (val Ω).compLpL 2 μT (u n) :=
      by rw [← he n,recover_time]
    simpa only [hh] using ht
  · intro L
    simpa only [ContinuousLinearMap.comp_apply,he] using (hw (L.comp ((curl Ω).compLpL 2 μT)))

end SingleControl.Pulse.Cartesian
