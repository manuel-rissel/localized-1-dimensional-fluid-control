module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.ShellReturns
public import Planar.FourierControl.BallField
public import FlowAnalysis.PuncturedTorus

/-! # A local nonlinear term excludes a nontrivial period or a common eigenvalue -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open LocalTorusForcing (toTorus toTorus_continuous)
open PhysicalMean (quotient)
open GlobalVectorCalculus (planarCurl)
open Metric
open PhysicalStress (directional)

variable {Z : Set Freq}

theorem disk_open (p : Plane) (r : ℝ) : IsOpen (disk p r) := by
  apply isOpen_lt _ continuous_const
  fun_prop

theorem disk_center (p : Plane) {r : ℝ} (hr : 0 < r) : p ∈ disk p r := by
  simpa [disk] using sq_pos_of_pos hr

theorem field_in_open (p : Plane) {O : Set Plane} (ho : IsOpen O) (hp : p ∈ O) :
    ∃ u : SmoothField, u ∈ solenoidalFields ∧
      tsupport (quotient u (smooth _) (periodic _)) ⊆ toTorus '' O ∧
      planarCurl (B u) =ᶠ[𝓝 p] (fun _ => 6) := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  obtain ⟨u,hu,hs,hc⟩ := local_field p (r := min r (1/4)) (by positivity)
    (by linarith [min_le_right r ((1:ℝ)/4)])
  exact ⟨u,hu,hs.trans (Set.image_mono ((closedBall_subset_closedBall (min_le_left _ _)).trans hb)),hc⟩

theorem off_curl {u : SmoothField} {x : Plane}
    (h : toTorus x ∉ tsupport (quotient u (smooth _) (periodic _))) :
    planarCurl (B u) x = 0 := by
  apply curl_zero_on
  filter_upwards [toTorus_continuous.continuousAt.eventually
    (notMem_tsupport_iff_eventuallyEq.mp h)] with y hy
  exact hy

theorem distinct_points (p z : Plane) {k : Freq} (h : ∀ n : ℤ, phase k z ≠ n) :
    toTorus p ≠ toTorus (p-z) := by
  intro he
  obtain ⟨n,hn⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles p (p-z)).mp he
  change p-z + Periodization.shift 1 n = p at hn
  have he' : z = Periodization.shift 1 n := by
    have := congrArg (fun v : Plane => v-(p-z)) hn
    simp only [add_sub_cancel_left] at this
    rw [this]
    abel
  apply h (ip k n)
  rw [he']
  simp [ip,phase_apply,Periodization.shift]

theorem subgroup_of_local (h : LocallySaturating (Modes.hull phases Z)) :
    AddSubgroup.closure Z = ⊤ := by
  by_contra hn
  obtain ⟨z,hz,k,_,hk⟩ := proper_period hn
  obtain ⟨p,r,hr,_,hl⟩ := h
  let O := disk p r ∩ toTorus ⁻¹' ({toTorus (p-z)}ᶜ)
  have ho : IsOpen O := (disk_open _ _).inter (isClosed_singleton.isOpen_compl.preimage
    toTorus_continuous)
  have hp : p ∈ O := ⟨disk_center p hr,distinct_points p z hk⟩
  obtain ⟨u,hu,hs,hc⟩ := field_in_open p ho hp
  have hf := fixed_smooth.mp (generated_fixed hz
    (hl u hu (hs.trans (Set.image_mono inter_subset_left))))
  have h0 : planarCurl (B u) (p-z) = 0 := by
    apply off_curl
    intro he
    obtain ⟨x,hx,hxe⟩ := hs he
    exact hx.2 hxe
  rw [← curl_translate z,hf,hc.eq_of_nhds] at h0
  norm_num at h0

theorem nonzero_square {k : Freq} (hk : k ≠ 0) : lenSq k ≠ 0 := by
  intro h
  apply hk
  unfold lenSq at h
  apply Prod.ext <;> change _ = (0:ℤ) <;> nlinarith [sq_nonneg k.1,sq_nonneg k.2]

theorem local_not_eigen {r : ℤ} (hr : r ≠ 0) (h : ∀ k ∈ Z, lenSq k = r)
    {v : SmoothField} (hv : v ∈ solenoidalFields) (hm : v ∈ Modes.hull phases Z)
    {p : Plane} (hc : planarCurl v =ᶠ[𝓝 p] (fun _ => 6)) : False := by
  have he : PhysicalTranslatedControl.laplacianField v = eigenvalue r • v := by
    apply RealSmoothSobolev.realize_injective 1
    rw [map_smul]
    exact eigen_hull 1 h hm
  have hμ : eigenvalue r ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 period_pos.ne') (by exact_mod_cast hr)
  have hz : v.val =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hc.eventuallyEq_nhds] with x hx
    have he' : ViscousProfiles.negativeLaplacian v x = eigenvalue r • v.val x :=
      congrArg (fun w : SmoothField => w.val x) he
    rw [NonlinearEnstrophy.negativeLaplacian_eq_rotated_curl v (smooth _) hv] at he'
    have h0 : PeriodicStationarity.planarGradient (planarCurl v) x = 0 := by
      simp [PeriodicStationarity.planarGradient,hx.fderiv_eq]
    rw [h0,show GlobalVectorCalculus.quarterTurn 0 = 0 by simp [GlobalVectorCalculus.quarterTurn],
      neg_zero,eq_comm,smul_eq_zero] at he'
    exact he'.resolve_left hμ
  have hh := hc.eq_of_nhds
  rw [curl_congr hz] at hh
  norm_num [planarCurl,directional] at hh

theorem lattice_of_local [Fintype Z] (hz : ∀ k ∈ Z, k ≠ 0)
    (h : LocallySaturating (Modes.hull phases Z)) : Lattice Z := by
  have hg := subgroup_of_local h
  refine ⟨hg,?_⟩
  by_contra hn
  obtain ⟨c,hc⟩ := common_circle hn
  have hne : Z.Nonempty := by
    by_contra hZ
    rw [Set.not_nonempty_iff_eq_empty.mp hZ,AddSubgroup.closure_empty] at hg
    exact bot_ne_top hg
  obtain ⟨k,hk⟩ := hne
  have hc' : c ≠ 0 := (hc k hk) ▸ nonzero_square (hz k hk)
  obtain ⟨p,r,hr,_,hl⟩ := h
  obtain ⟨u,hu,hs,hcurl⟩ := field_in_open p (disk_open p r) (disk_center p hr)
  have hm := hl u hu hs
  rw [generated_shell hc] at hm
  exact local_not_eigen hc' hc (B_sol _) (mem_hull_image hm) hcurl

end Planar.FourierControl
