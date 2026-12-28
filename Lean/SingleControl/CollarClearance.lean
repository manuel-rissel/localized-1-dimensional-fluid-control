module

public import SingleControl.CollarWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The clearance test and first-exit argument for a full physical leg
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

variable {P : Projection w z f R} {A : Action w f Ω} {x₀ x y : Plane} {r K C D κ : ℝ}

/-- A frozen reference and an error allowance below the available margin. -/
structure Room (P : Projection w z f R) (Ω : Set Plane) (h : ℝ) (x₀ : Plane) (κ C : ℝ) : Prop where
  fluid : x₀ ∈ Ω
  thick : ∀ x, dist x x₀ ≤ C*h → x ∈ shell f (R/4)
  small : C*h < κ

theorem room_eventually (P : Projection w z f R) (b : Band f Ω E δ R) (C : ℝ) (hκ : 0 < κ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x₀ ∈ Ω, x₀ ∈ inner f (R/8) → Room P Ω h x₀ κ C := by
  obtain ⟨r,hr,he⟩ := b.margin
  have ht : Tendsto (fun h => C*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds hr),ht.eventually (gt_mem_nhds hκ)] with h hu hv
  exact fun x hx hs => ⟨hx,fun y hy => he _ hs _ (hy.trans_lt hu),hv⟩

theorem Room.mono (m : Room P Ω h x₀ κ C) (hh : 0 < h) (hd : D ≤ C) :
    Room P Ω h x₀ κ D := by
  have he := mul_le_mul_of_nonneg_right hd hh.le
  exact ⟨m.fluid,fun x hx => m.thick _ (hx.trans he),he.trans_lt m.small⟩

theorem Room.safe (m : Room P Ω h x₀ κ C) (b : Band f Ω E δ R) (hh : 0 < h)
    (e : Close P h x₀ C x y) (hy : κ ≤ y.2) : x ∈ Ω ∩ shell f (R/4) := by
  have hx := m.thick x e.physical
  refine ⟨(P.side b hh hx).mpr ?_,hx⟩
  have h₁ := e.scaled.trans_lt m.small
  rw [Prod.dist_eq,max_lt_iff] at h₁
  have h₂ := h₁.2
  rw [Real.dist_eq,abs_lt] at h₂
  linarith [h₂.1]

theorem Suitable.clearance (a : Suitable P h K l A)
    (b : Band f Ω E δ R) (hh : 0 < h) (hr : |r| ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hκ : 0 < κ) (m : Room P Ω h x₀ κ (growth K C))
    {u : ℝ → Plane}
    (hu : ∀ v ∈ Icc (0:ℝ) 1, HasDerivAt u (r • l.velocity (P.B x₀) (u v)) v)
    (hd : ∀ v ∈ Icc (0:ℝ) 1, κ ≤ (u v).2) (h₀ : Close P h x₀ C x (u 0)) :
    ∀ t ∈ Icc (0:ℝ) 1, A.path r x t ∈ Ω ∩ shell f (R/4) ∧
      Close P h x₀ (growth K C) (A.path r x t) (u t) := by
  let S := A.path r x ⁻¹' (Ω ∩ shell f (R/4))
  have ho : IsOpen Ω := b.regular ▸ (show IsOpen (interior (closure Ω)) from isOpen_interior)
  have hb := b.shrink (r := R/4) (by linarith [b.positive]) (by linarith [b.positive])
  have hs : IsOpen S := (ho.inter hb.shell_open).preimage (A.continuous r x)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (h : Ico 0 t ⊆ S) :=
    a.before_exit hh hK hC hr b m.fluid hu (fun v hv => hκ.le.trans (hd v hv)) h₀ ht
      (fun _ hv => h hv)
  have hi := continue_open hs (fun t ht h => m.safe b hh (he t ht h) (hd t ht))
  exact fun t ht => ⟨hi ht,he t ht (fun _ hu => hi ⟨hu.1,hu.2.le.trans ht.2⟩)⟩

end SingleControl.CollarWave
