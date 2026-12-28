module
public import SingleControl.Theorems.JointLimitStability

/-! # Passing to zero angle for the nonlinear equation with the joint load -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace


open Planar.ArcControl

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {y : Cone.Rough.BoundaryData c}
  {u : Lp ℝ 2 (time T)} {Y : H (interior A)} {α : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {ι : Type} [Fintype ι] {z : ι → Cone.Rough.BoundaryData c} {e : ι → Wall L}
  {r : ι → Lp ℝ 2 (time T)} {β : ι → ℝ → ℝ}

variable {X : ℕ → Solenoidal (interior A)} {J : ℕ → Reset.Drive (interior A) T} {U : ℕ → Lp ℝ 2 (time T)}
  {R : ℕ → ι → Lp ℝ 2 (time T)}
  {B' D' : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T} {e' : ℕ → ι → Wall L}
  {M' : ℕ → Scalar (interior A) →L[ℝ] H (interior A)} {μ' : ℕ → ℝ} {α' : ℕ → ℝ → ℝ}

theorem slot_continuous (q : SlotAnswer tube dom l s x j y z u r B D e)
    (q' : ∀ n, SlotAnswer tube dom l s (X n) (J n) y z (U n) (R n) (B' n) D e)
    (hs : 0 < s) (hT : s < T) (hy : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ H₀)
    (h : Channel Y α u B C) (h' : ∀ n, Channel Y (α' n) (U n) (B' n) C)
    (hw : Transported D (window a b μ M N))
    (hx : Tendsto (fun n => (X n).val) atTop (𝓝 x.val)) (hj : Tendsto J atTop (𝓝 j))
    (hu : Tendsto U atTop (𝓝 u)) (hr : ∀ i, Tendsto (fun n => R n i) atTop (𝓝 (r i))) :
    Tendsto (fun n => (q' n).endValue) atTop (𝓝 q.endValue) := by
  have hv := force_limit dom hj ((scaled_limit y hu).add (sumTrace_limit z hr))
  have hh := sumErrors_limit tube dom e hr
  exact stable_terminal dom hs hT hx (hv.add hh)
    (fun n => gap_right ((h' n).distance h hy) D) (channel_zero hu H₀)
    tendsto_const_nhds (fun n => drift_add (window_bound hw) (h' n).bound)
    (fun n => (q' n).combined) q.combined hj (fun n => (q' n).final) q.final

theorem total_load_limit (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (y : Cone.Rough.BoundaryData c) (z : ι → Cone.Rough.BoundaryData c)
    (hj : Tendsto J atTop (𝓝 j)) (hu : Tendsto U atTop (𝓝 u))
    (hr : ∀ i, Tendsto (fun n => R n i) atTop (𝓝 (r i)))
    (he : ∀ i, Tendsto (fun n => e' n i) atTop (𝓝 0)) :
    Tendsto (fun n => Cone.Rough.wallLoad dom 1 (J n) (scaled y (U n) + sumTrace z (R n)) +
      sumErrors tube dom (e' n) (R n)) atTop
      (𝓝 (Cone.Rough.wallLoad dom 1 j (scaled y u + sumTrace z r))) := by
  have hv := force_limit dom hj ((scaled_limit y hu).add (sumTrace_limit z hr))
  exact (hv.add (sumErrors_zero tube dom he hr)).mono_right
    (le_of_eq (congrArg nhds (add_zero _)))

private theorem slot_path {g : Signals c T} {C' : ℝ}
    (q' : ∀ n, SlotAnswer tube dom l s (X n) (J n) y z (U n) (R n) (B' n) (D' n) (e' n))
    (hs : 0 < s) (hT : s < T) (hy : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ H₀)
    (h : Channel Y α u B C) (h' : ∀ n, Channel Y (α' n) (U n) (B' n) C')
    (hw : ∀ n, Transported (D' n) (window a b (μ' n) (M' n) N))
    (hx : Tendsto (fun n => (X n).val) atTop (𝓝 x.val)) (hj : Tendsto J atTop (𝓝 j))
    {w : Cone.Rough.V (interior A) T} {W : ℝ → H (interior A)}
    (hw₀ : Path l 1 x.val w (Cone.Rough.wallLoad dom 1 j g + B w) W)
    (hf : FinalBalance l s j w W)
    (hh : Tendsto (fun n => Cone.Rough.wallLoad dom 1 (J n) (scaled y (U n) + sumTrace z (R n)) +
      sumErrors tube dom (e' n) (R n)) atTop (𝓝 (Cone.Rough.wallLoad dom 1 j g)))
    (hu : Tendsto U atTop (𝓝 u))
    (hm : Tendsto (fun n => ‖M' n + μ' n • N‖) atTop (𝓝 0)) :
    Tendsto (fun n => (q' n).endValue) atTop (𝓝 (Mesh.vorticity (interior A) W T)) := by
  exact slot_angle_terminal (N' := fun _ => N) dom hs hT hx hh
    (fun n => (h' n).distance h hy) (channel_zero hu H₀) (fun n => (h' n).bound)
    hw hm (fun n => (q' n).combined) hw₀ hj (fun n => (q' n).final) hf

theorem slot_target {z₀ : Scalar (interior A)} {g : Signals c T} {C' : ℝ}
    (q' : ∀ n, SlotAnswer tube dom l s (X n) (J n) y z (U n) (R n) (B' n) (D' n) (e' n))
    (hs : 0 < s) (hT : s < T) (hy : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ H₀)
    (h : Channel Y α u B C) (h' : ∀ n, Channel Y (α' n) (U n) (B' n) C')
    (hw : ∀ n, Transported (D' n) (window a b (μ' n) (M' n) N))
    (hx : Tendsto (fun n => (X n).val) atTop (𝓝 x.val)) (hj : Tendsto J atTop (𝓝 j))
    (hu : Tendsto U atTop (𝓝 u)) (hr : ∀ i, Tendsto (fun n => R n i) atTop (𝓝 (r i)))
    (hg : g = scaled y u + sumTrace z r) (hi : JointWall.Idle s α g)
    (hz : JointWall.Reads dom Y x j α g z₀)
    (he : ∀ i, Tendsto (fun n => e' n i) atTop (𝓝 0)) (hm : Tendsto (fun n => ‖M' n + μ' n • N‖) atTop (𝓝 0)) :
    Tendsto (fun n => (q' n).endValue) atTop (𝓝 z₀) := by
  subst g
  obtain ⟨_,hn,ht⟩ := h.physical
  obtain ⟨w,W,hw₀,hf,hz₀⟩ := read_path hn ht hz hi hs.le l
  rw [← hz₀]
  exact slot_path q' hs hT hy h h' hw hx hj hw₀ hf
    (total_load_limit tube dom y z hj hu hr he) hu hm

end SingleControl.Calibration
