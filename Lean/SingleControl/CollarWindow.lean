module

public import SingleControl.CollarRetention
public import SingleControl.PacketCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A uniform flux margin around any interior regular height
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

/-- A smaller open height band with compact closure and a common lower
bound for t times the absolute slope on every inverse branch. -/
structure Window (B : Inlet.Band p t) (U : Set ℝ) (u : ℝ) where
  left : ℝ
  right : ℝ
  mem : u ∈ Ioo left right
  inside : Icc left right ⊆ U
  m : ℝ
  positive : 0 < m
  flux : ∀ i : Inlet.Fibre p t, ∀ v ∈ Icc left right, m ≤ v * |deriv p.u (B.a i v)|

theorem window_exists (B : Inlet.Band p t) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hu : u ∈ U) : Nonempty (Window B U u) := by
  let := Classical.choice (finite_branches B)
  obtain ⟨a,b,hu',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hu)
  obtain ⟨l,hal,hlu⟩ := exists_between hu'.1
  obtain ⟨r,hur,hrb⟩ := exists_between hu'.2
  have hi : Icc l r ⊆ U := fun _ hv => hsub ⟨hal.trans_le hv.1,hv.2.trans_lt hrb⟩
  have he : ∀ᶠ m : ℝ in 𝓝[>] 0, ∀ i : Inlet.Fibre p t, ∀ v ∈ Icc l r,
      m ≤ v * |deriv p.u (B.a i v)| := by
    apply eventually_all.mpr
    intro i
    have hc : ContinuousOn (fun v => v * |deriv p.u (B.a i v)|) (Icc l r) :=
      continuousOn_id.mul (((smooth_deriv p.smooth_u).continuous.comp_continuousOn
        ((B.smooth i).continuousOn.mono (hi.trans hs))).abs)
    have hp (v : ℝ) (hv : v ∈ Icc l r) : 0 < v * |deriv p.u (B.a i v)| :=
      mul_pos (B.positive.trans (hs (hi hv)).1) (abs_pos.mpr (B.slope_ne _ (hs (hi hv))))
    obtain ⟨m,hm,hm'⟩ := isCompact_Icc.exists_forall_le' hc hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hm)] with k hk
    exact fun v hv => (le_of_lt hk).trans (hm' v hv)
  obtain ⟨m,hm,hm'⟩ := (eventually_small.and he).exists
  exact ⟨l,r,⟨hlu,hur⟩,hi,m,hm.1,hm'⟩

end SingleControl.CollarWave
