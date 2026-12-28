module

public import SingleControl.CollarPatch
public import SingleControl.WavePacketMotions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Returning to the actual unregularized branch coordinates
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

open Metric

variable {K V : Set ℝ} {M s : ℝ} {P : Projection w z f R}

/-- Genuine location in the enlarged collar. The phase is a real lift,
the normal factor is the absolute wall derivative at the current point. -/
def AtLevel (w : Wall L U) (f : Frame L) (R h : ℝ) (x : Plane) (S : Set Plane) :=
  ∃ s, w.q s ∈ U ∧ ∃ d ∈ Ioo 0 (R/4), f.chart s d = x ∧ w.location h s d ∈ S

def Exact (P : Projection w z f R) (Ω : Set Plane) (K : Set ℝ) (h M : ℝ) :=
  ∀ s, w.q s ∈ K → ∀ d ∈ Ioc 0 (R/8), ∀ x ∈ Ω ∩ shell f (R/4),
    dist x (f.chart s d) ≤ M*h → ∀ S, P.scaled h x ∈ S → AtLevel w f R h x S

theorem exact_eventually (P : Projection w z f R) (b : Band f Ω E δ R)
    (hc : IsCompact K) (ho : IsOpen V) (hk : K ⊆ V) (hu : V ⊆ U)
    (hz : w.Matches z V) (M : ℝ) : ∀ᶠ h : ℝ in 𝓝[>] 0, Exact P Ω K h M := by
  obtain ⟨r,hr,he⟩ := hc.exists_thickening_subset_open ho hk
  obtain ⟨t,ht,ht'⟩ := Metric.uniformContinuousOn_iff.mp
    (b.tube.compact.uniformContinuousOn_of_continuous
      P.smB.continuous.snd.continuousOn) r hr
  have hl : Tendsto (fun h => M*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul M
  filter_upwards [hl.eventually (gt_mem_nhds ht)] with h hm
  intro s hs d hd x hx hdist S hS
  obtain ⟨hx₀,_,hb,_⟩ := incident P b hz (hk hs) hd h
  obtain ⟨a,_,e,he',hr',rfl⟩ := b.in_shell hx.1 hx.2
  have ha := ht' _ (subset_closure hx.1) _ (subset_closure hx₀) (hdist.trans_lt hm)
  simp only [P.slow a e hr',hb,Wall.frozen] at ha
  have ht'' := he (mem_thickening_iff.mpr ⟨_,hs,ha⟩)
  exact ⟨a,hu ht'',e,⟨he'.1,(le_abs_self _).trans_lt hr'⟩,rfl,
    (P.scale_exact hz h a e ht'' hr').1 ▸ hS⟩

end SingleControl.CollarWave
