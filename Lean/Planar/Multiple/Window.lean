module

public import Planar.Multiple.Path

/-! # A common final pulse window for one chosen coordinate -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : C(K,X Ω)} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

/-- For each parameter choose a smooth scalar test near the unperturbed
terminal vorticity. On a common final time interval, solutions starting
at the unperturbed state remain close to this test plus the primitive
of the extra forcing times the profile vorticity. -/
theorem window [CompactSpace K] (j : ι) (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (ha : Packet T α) (hw : curl Ω (w j) ∈ TestSpace Ω)
    {u : ∀ k, EnergyVelocity Ω ν T (val Ω (y k)) (drive F w (α k))}
    (q : ∀ k, CurlPath (u k)) (M ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ Ioo 0 T, ∀ k : K,
      ∀ {g β : ℝ → ℝ}, (∀ t, HasDerivAt g (β t) t) → Continuous β →
      (∀ t ∈ Icc 0 T, |g t| ≤ M) → g s = 0 →
      ∀ {v : EnergyVelocity Ω ν T (val Ω (y k)) (load (drive F w (α k)) (val Ω (w j)) β)}
        (p : CurlPath v), p.z s = (q k).z s →
        ‖p.z T - ((q k).z T + g T • curl Ω (w j))‖ < ε := by
  let I := Icc (0:ℝ) T
  let b : I := ⟨T,hT.le,le_rfl⟩
  let Z (t : I) (k : K) := (q k).z t
  have hc : Continuous (fun x : I × K => Z x.1 x.2) := continuous_paths dom hν hf ha q
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  choose C _ hp using (fun v : TestSpace Ω => Seed.estimate dom hν hw v M r hr)
  let P (s : I) (k : K) := ∃ v : TestSpace Ω,
    ‖Z b k - v.val‖ < r ∧
    ‖Z s k - v.val‖^2 + ((T - (s : ℝ))*C v + (3/ν)*Free.tailEnergy T F (T-s)) < r^2
  have hu : ∀ᶠ s : I in 𝓝 b, ∀ k ∈ (univ : Set K), P s k := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro k _
    obtain ⟨v,hv⟩ := (testSpace_dense dom.isOpen).exists_dist_lt (Z b k) hr
    have hd : ‖Z b k - v.val‖ < r := by rwa [←dist_eq_norm]
    have hb : Continuous (fun x : I × K => ‖Z b x.2 - v.val‖) :=
      ((hc.comp (continuous_const.prodMk continuous_snd)).sub continuous_const).norm
    have hi : Continuous (fun x : I × K => ‖Z x.1 x.2 - v.val‖^2) :=
      (hc.sub continuous_const).norm.pow 2
    have hd' : Tendsto (fun x : I × K => T - (x.1 : ℝ)) (𝓝 (b,k)) (𝓝 0) := by
      have htime : Continuous (fun x : I × K => T - (x.1 : ℝ)) := by fun_prop
      simpa [b] using (htime.continuousAt (x := (b,k))).tendsto
    have ht := (Free.tailEnergy_small hT hf).comp hd'
    have hsmall : ‖Z b k - v.val‖^2 + (0 * C v + (3/ν)*0) < r^2 := by
      simpa using (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hd
    have hl := (hi.continuousAt (x := (b,k))).tendsto.add
      ((hd'.mul_const (C v)).add (ht.const_mul (3/ν)))
    filter_upwards [(hb.continuousAt (x := (b,k))).tendsto.eventually (gt_mem_nhds hd),
      hl.eventually (gt_mem_nhds hsmall)] with x h₁ h₂ using ⟨v,h₁,h₂⟩
  obtain ⟨J,hJ,hJ',hsub⟩ := ha.common
  have hJ₀ : ∃ d, d < T ∧ 0 ≤ d ∧ ∀ t ∈ J, t ≤ d := by
    rcases J.eq_empty_or_nonempty with h|h
    · exact ⟨0,hT,le_rfl,by simp [h]⟩
    · obtain ⟨d,hd,hmax⟩ := hJ.exists_isGreatest h
      exact ⟨d,(hJ' hd).2,(hJ' hd).1.le,fun _ h => hmax h⟩
  obtain ⟨d,hd,hd₀,hmax⟩ := hJ₀
  have evt : ∀ᶠ s : ℝ in 𝓝[<] T, ∀ hs : s ∈ I, ∀ k ∈ (univ : Set K), P ⟨s,hs⟩ k := by
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hu
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds T hδ)] with s hs hs'
    exact hball (y := (⟨s,hs'⟩ : I)) hs
  obtain ⟨s,hs,hsd,hsT⟩ := (evt.and
    (((eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  change s < T at hsT
  have hs' : s ∈ I := ⟨hd₀.trans hsd.le,hsT.le⟩
  refine ⟨s,⟨hd₀.trans_lt hsd,hsT⟩,?_⟩
  intro k g β hg hβ hM hgs v p hps
  obtain ⟨m,hm,hm'⟩ := hs hs' k (mem_univ k)
  have hforce :
      (∫ t in s..T, ‖drive F w (α k) t‖^2) = Free.tailEnergy T F (T-s) := by
    rw [Free.tailEnergy, ite_eq_right (not_le_of_gt (sub_pos.mpr hsT)),sub_sub_cancel]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hsT.le] at ht
    have hzero : ∀ i, α k i t = 0 := fun i => image_eq_zero_of_notMem_tsupport
      (fun hj => (not_le.mpr (hsd.trans_le ht.1)) (hmax t (hsub k i hj)))
    simp only [drive_eq F w hzero]
  have hbnd := hp m (drive_mem (ha.pulses k) hf w) hg hβ hM p s hs' hgs
    (by rw [hps,hforce]; exact hm')
  rw [←dist_eq_norm] at hbnd
  rw [←dist_eq_norm]
  refine lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hbnd ?_).trans_eq (add_halves ε))
  rw [dist_add_right,dist_comm]
  exact (dist_eq_norm _ _).trans_lt hm

end Planar.Interior.Multiple
