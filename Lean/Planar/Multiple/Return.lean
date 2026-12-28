module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Multiple.Comparison
public import Planar.InteriorProof.SteadyEstimate
public import Planar.InteriorProof.Values

/-! # The return property and the two possible moment obstructions -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open Passage

variable {s S : ℝ} {dom : Domain Ω Γ} {D : Data Ω} {Y : Motion Ω} {v z : X Ω}

/-- Proposition 4.3 for several profiles, in the vorticity representation.
The support and transport hypotheses are expressed by valid spatial
tests and density of tests transported along Y. -/
theorem transfer (hS : 0 < S) (hs : s ∈ Icc 0 S)
    (hD : D ∈ valid dom) (hf : reconstruction dom.curl_bijective D.1 ∈ universal w)
    (h0 : Available dom (universal w) Y 0) (he : Available dom (universal w) Y S)
    (hy : Euler dom Y D 0 S) (hp : Rich dom Y S)
    (hv : v ∈ universal w) (hr : Response dom Y s S v z) : z ∈ universal w :=
  universal_of_comparison dom (return_comparison hS hs hD hf h0 he hy hv (hr.pair hp hs))

variable {O : Set Plane}

theorem steady_return (u : tests dom O) (a : ℝ) (hu : u.val ∈ universal w)
    (hb : Tests.B u u ∈ universal w) (v : X Ω) (hv : v ∈ universal w) :
    Transport.linearized u a v ∈ universal w := by
  have hD : reconstruction dom.curl_bijective (Passage.drive u a).1 ∈ universal w := by
    change reconstruction dom.curl_bijective ((a*a) • Tests.scalarB u u) ∈ _
    rw [map_smul,← Tests.curl_B,reconstruction_curl]
    exact (universal w).smul_mem _ hb
  have hu' (t : ℝ) : Available dom (universal w) (steady u a) t := by
    change reconstruction dom.curl_bijective ((-a) • curl Ω u.val) ∈ _
    rw [map_smul,reconstruction_curl]
    exact (universal w).smul_mem _ hu
  exact transfer zero_lt_one (left_mem_Icc.mpr zero_le_one)
    (drive_valid u a) hD (hu' 0) (hu' 1)
    (steady_euler u a) (steady_rich u a) hv (steady_response u a v)

theorem constant_stable (dom : Domain Ω Γ) (w : ι → X Ω) :
    Returns.Stable (Transport.constantRule dom) (universal w) := by
  rintro _ _ _ _ ⟨O,u,a,rfl,rfl,rfl,rfl⟩ hu _ hb v hv
  exact steady_return u a hu hb v hv

theorem classification (dom : Domain Ω Γ) (ho : IsOpen O) (hsub : O ⊆ Ω)
    (hn : O.Nonempty) (hconn : IsPreconnected O)
    (hl : PatchConvections (universal w) O) :
    Propagates (universal w) ∧ Nonempty (TraceData (universal w)) := by
  have hc := universal_closed w
  have he := constant_stable dom w
  have hlocal := localCurls_of_convections dom ho hconn hn hsub hc hl
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  exact Tests.classification ho hsub hn hlocal (Tests.traceRich dom ho hn hsub hG) hG.flux
    (Tests.allValues dom ho hsub hn) (constant_paths dom O).paths hc he

theorem moment_form (dom : Domain Ω Γ) (ho : IsOpen O) (hsub : O ⊆ Ω)
    (hn : O.Nonempty) (hconn : IsPreconnected O)
    (hl : PatchConvections (universal w) O) : MomentForm (universal w) := by
  obtain ⟨h,⟨d⟩⟩ := classification dom ho hsub hn hconn hl
  exact moment_form_of_traces dom h d

end Planar.Interior.Multiple
