module
public import SingleControl.CalibrationMeshLimit
public import SingleControl.MeshSignalPair
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Time amplitudes for the target and compensated families -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1500000


open Planar.ArcControl
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {T C M : ℝ} {Y : H Ω}
  {α α' : ℝ → ℝ} {r r' : Lp ℝ 2 (time T)}
  {B B' : Cone.Rough.V Ω T →L[ℝ] Load Ω T}


variable {β a₀ b₀ φ ψ : ℝ → ℝ} {a b s : ℝ}
  {y z : Cone.Rough.BoundaryData c} {g : Signals c T}
  {U : ℕ → Lp ℝ 2 (time T)} {V : ℕ → ℝ → ℝ}

theorem amplitude_exists (T : ℝ) (ha : Continuous α) :
    ∃ r : Lp ℝ 2 (time T), ⇑r =ᵐ[time T] α := by
  have hm : MemLp α 2 (time T) := ha.continuousOn.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Icc (Subset.refl _)
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

theorem amplitude_window (hr : ⇑r =ᵐ[time T] α) (ha : tsupport α ⊆ Ioo a b) :
    ⇑r =ᵐ[time T] (Ioc a b).indicator α := by
  apply hr.trans
  exact Eventually.of_forall fun t => by
    by_cases h : t ∈ Ioc a b
    · exact (indicator_of_mem h α).symm
    rw [indicator_of_notMem h]
    exact image_eq_zero_of_notMem_tsupport (fun ht => h (Ioo_subset_Ioc_self (ha ht)))

theorem amplitude_limit {I : Set ℝ} (hr : ⇑r =ᵐ[time T] α)
    (hu : ∀ n, ⇑(U n) =ᵐ[time T] V n)
    (hi : ∀ᵐ t ∂time T, t ∉ I → ∀ n, V n t = α t)
    (hv : TendstoUniformlyOn V α atTop I) :
    Tendsto U atTop (𝓝 r) := by
  let L : ℝ →L[ℝ] Lp ℝ 2 (time T) := Lp.constL 2 (time T) ℝ
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (L.continuous.continuousAt (x := 0)) ε he
  have hl : ‖Lp.const 2 (time T) (δ/2)‖ < ε := by
    have hh := hd (x := δ/2) (by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
    rwa [map_zero,dist_zero_right] at hh
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv (δ/2) (by positivity)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_norm_of_ae_le ?_) hl
  filter_upwards [hr,hu n,hi,Lp.coeFn_sub (U n) r,Lp.coeFn_const 2 (time T) (δ/2)]
    with t ht hu' hi' hd' hc
  rw [hd',Pi.sub_apply,ht,hu',hc,← dist_eq_norm]
  by_cases h : t ∈ I
  · rw [dist_comm]
    exact (hn t h).le.trans (le_abs_self _)
  rw [hi' h n,dist_self]
  exact norm_nonneg _

theorem full_limit (hr : ⇑r =ᵐ[time T] α) (hu : ∀ n, ⇑(U n) =ᵐ[time T] V n)
    (hv : TendstoUniformlyOn V α atTop (Icc 0 T)) :
    Tendsto U atTop (𝓝 r) := by
  refine amplitude_limit hr hu ?_ hv
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact fun h => absurd ht h

theorem local_limit (hr : ⇑r =ᵐ[time T] α) (hu : ∀ n, ⇑(U n) =ᵐ[time T] V n)
    (hs : tsupport α ⊆ Ioo a b) (hs' : ∀ n, tsupport (V n) ⊆ Ioo a b)
    (hv : TendstoUniformlyOn V α atTop (Icc a b)) :
    Tendsto U atTop (𝓝 r) := by
  refine amplitude_limit hr hu (Eventually.of_forall ?_) hv
  intro t ht n
  rw [image_eq_zero_of_notMem_tsupport (fun h => ht (Ioo_subset_Icc_self (hs' n h))),
    image_eq_zero_of_notMem_tsupport (fun h => ht (Ioo_subset_Icc_self (hs h)))]

theorem paired_signal
    (hG : ∀ᵐ t ∂time T, ⇑(g t) =ᵐ[Cone.Inlet.ds c] fun y => α t * φ y + β t * ψ y)
    (h₀ : ⇑y =ᵐ[Cone.Inlet.ds c] φ) (h₁ : ⇑z =ᵐ[Cone.Inlet.ds c] ψ)
    (hr : ⇑r =ᵐ[time T] α) (hr' : ⇑r' =ᵐ[time T] β) :
    g = scaled y r + scaled z r' := by
  apply Lp.ext
  filter_upwards [Mesh.signal_pair hG h₀ h₁,hr,hr',scaled_eq y r,scaled_eq z r',
    Lp.coeFn_add (scaled y r) (scaled z r')] with t h h₁ h₂ h₃ h₄ h₅
  rw [h₅,Pi.add_apply,h₃,h₄,h₁,h₂,h]

theorem paired_idle (hs : 0 ≤ s) (hb : b ≤ s) (ha : tsupport α ⊆ Ioo a b)
    (hd : tsupport β ⊆ Ioo a b)
    (hr : ⇑r =ᵐ[time T] α) (hr' : ⇑r' =ᵐ[time T] β)
    (he : g = scaled y r + scaled z r') : JointWall.Idle s α g := by
  have hi : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs
  subst g
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae_restrict_of_subset hi hr,
    ae_restrict_of_ae_restrict_of_subset hi hr',ae_restrict_of_ae_restrict_of_subset hi (scaled_eq y r),
    ae_restrict_of_ae_restrict_of_subset hi (scaled_eq z r'),
    ae_restrict_of_ae_restrict_of_subset hi (Lp.coeFn_add (scaled y r) (scaled z r'))]
    with t ht h₁ h₂ h₃ h₄ h₅
  have hv : α t = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (hb.trans ht.1).not_gt (ha h).2)
  have hw : β t = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (hb.trans ht.1).not_gt (hd h).2)
  exact ⟨hv,by rw [h₅,Pi.add_apply,h₃,h₄,h₁,h₂,hv,hw,zero_smul,zero_smul,zero_add]⟩

end SingleControl.Calibration
