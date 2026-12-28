module
public import SingleControl.ForceFloorEndpoint

/-! # A universal vorticity increment for the original physical equation -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
open Planar.ArcControl
open scoped ContDiff
variable {c : Arcs Ω Γ} {p : Densities c} {φ α : ℝ → ℝ} {F G : ℝ → H Ω}
  {x : H Ω} {s b t : ℝ}

open Reset
variable {R : ℝ} {y : X Ω}

def Pulse.error (P : Pulse Ω ν T) (R C : ℝ) :=
  (P.amplitude R)^2 * P.exit + (3/(2*ν)) *
    (C * Real.sqrt P.δ + C * Real.sqrt P.δ + (P.amplitude R)^2 * (C * Real.sqrt P.δ))

theorem Series.error_limit (L : Series Ω ν T) (hν : 0 < ν) (R C : ℝ) :
    Tendsto (fun n => (L.P n).error R C) atTop (𝓝 0) := by
  have h := (L.amplitudes hν R).pow 2
  have h₀ := L.short.sqrt.const_mul C
  simpa only [Pulse.error,Real.sqrt_zero,mul_zero,add_zero] using
    (h.mul L.damped).add (((h₀.add h₀).add (h.mul h₀)).const_mul (3/(2*ν)))

theorem pulse_bound (dom : Domain Ω Γ) (hν : 0 < ν)
    (hf : MemLp F 2 τ) (R B : ℝ) :
    ∃ C : ℝ, ∀ (P : Pulse Ω ν T) (w : X Ω), ‖curl Ω w‖^2 ≤ B^2 →
      ∀ {a : EnergyVelocity Ω ν P.δ (val Ω w) (move P.start (F+P.force R))} (r : CurlPath a)
        {b : EnergyVelocity Ω ν P.δ (val Ω w) (move P.start F)} (q : CurlPath b),
      ‖r.z P.δ - q.z P.δ - P.amplitude R • curl Ω P.y‖^2 ≤ P.error R C := by
  let M := 1 + B^2 + ν⁻¹ * (2 * (cost F 0 T + R^2))
  have hc₀ := cost_nonneg F 0 T
  have hM : 1 ≤ M := by
    unfold M
    exact (le_add_of_nonneg_right (sq_nonneg B)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨C,_,hc⟩ := uniform_wind dom hν (zero_le_one.trans hM)
  refine ⟨C,?_⟩
  intro P w hw a r b q
  have hd := P.small.1
  have ht := P.start_pos.le
  have h₁ := move_mem ht hd.le P.stop hf
  have hr := hf.add (P.force_mem R)
  have h₂ := move_mem ht hd.le P.stop hr
  have hu {G : ℝ → H Ω} (hg : MemLp G 2 τ)
      (hg' : cost G 0 T ≤ 2 * (cost F 0 T + R^2)) :
      ‖curl Ω w‖^2 + ν⁻¹ * (∫ t in Icc 0 P.δ, ‖move P.start G t‖^2) ≤ M :=
    add_le_add (hw.trans (le_add_of_nonneg_left zero_le_one))
      (mul_le_mul_of_nonneg_left ((move_cost ht hd.le P.stop hg).trans hg') (inv_nonneg.mpr hν.le))
  have hq := hc hd h₁ (hu hf (by linarith only [hc₀,sq_nonneg R])) q
  have hq' := hc hd h₂ (hu hr ((add_cost hf (P.force_mem R)).trans_eq
    (by rw [P.force_cost dom hν]))) r
  have hp := hc (x := P.y) (F := fun _ => 0) hd (memLp_const _)
    (by simpa only [P.unit,one_pow,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,integral_zero,mul_zero,add_zero] using hM) P.path
  refine (residual (c := P.amplitude R) hν hd.le h₁ h₂ r q P.path ?_).trans ?_
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [move,Pi.add_apply,P.force_active R ht,Pulse.localForce]
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hq' hq) (mul_le_mul_of_nonneg_left hp (sq_nonneg _))) (by positivity))

theorem Series.remainder (L : Series Ω ν T) (dom : Domain Ω Γ) (hν : 0 < ν)
    (hT : 0 < T) (hf : MemLp F 2 τ) (R : ℝ) (ha : Planar.Interior.Pulse T α)
    (hy : Wall.Ends p φ ν T x F α y) {z : ℕ → X Ω}
    (hz : ∀ n, Wall.Ends p φ ν T x (F+(L.P n).force R) α (z n)) :
    Tendsto (fun n => curl Ω (z n) - curl Ω y -
      (L.P n).amplitude R • curl Ω (L.P n).y) atTop (𝓝 0) := by
  obtain ⟨m,hm₀,hm⟩ := hy
  have hsub : Icc (T/2) T ⊆ Ioc 0 T := Icc_subset_Ioc_left (half_pos hT)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (m.curl_continuous.mono hsub)
  obtain ⟨C,hC⟩ := pulse_bound dom hν hf R B
  have hl : Tendsto (fun n => (L.P n).start) atTop (𝓝 T) := by
    simpa only [Pulse.start,sub_zero] using (tendsto_const_nhds (x := T)).sub L.short
  have hzero : ∀ᶠ n in atTop, ∀ t, (L.P n).start ≤ t → α t = 0 := by
    have hne : T ∉ tsupport α := fun h => lt_irrefl _ (ha.support h).2
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
      ((isClosed_tsupport α).isOpen_compl.mem_nhds hne)
    filter_upwards [L.short.eventually (gt_mem_nhds hε)] with n hn
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hu
    have ht' := (ha.support hu).2
    apply he _ hu
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr ht')]
    unfold Pulse.start at ht
    linarith
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := (L.error_limit hν R C).sqrt
  rw [Real.sqrt_zero] at hh
  refine tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hl.eventually (le_mem_nhds (half_lt_self hT)),hzero] with n hn ho
  let P := L.P n
  have hs : P.start ∈ Icc (T/2) T := ⟨hn,P.start_lt.le⟩
  obtain ⟨w,hw,hw'⟩ := strong_start m (hsub hs) (ho _ le_rfl)
  obtain ⟨b,q,hq⟩ := terminal_path dom hν hf m hm P.start_pos.le P.small.1 P.stop ho hw
  obtain ⟨u,hu₀,hu⟩ := hz n
  have hi : u.U P.start = val Ω w :=
    (common_prefix dom hν hf m u (hu₀.trans hm₀.symm) (Ioc_subset_Icc_self (hsub hs))
      (fun _ ht => by rw [Pi.add_apply,P.force_zero R ht.2,add_zero])).trans hw
  obtain ⟨a,r,hr⟩ := terminal_path dom hν (hf.add (P.force_mem R)) u hu P.start_pos.le
    P.small.1 P.stop ho hi
  have hh' := hC P w (by rw [hw']; exact pow_le_pow_left₀ (norm_nonneg _) (hB _ hs) 2) r q
  rw [hr,hq] at hh'
  exact Real.le_sqrt_of_sq_le hh'

end SingleControl.ForceFloor
