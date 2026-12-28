module

public import Boundary.Cell
public import Boundary.Compression
public import Boundary.Observations
public import Boundary.Uniform

/-!
# From the cycle estimates to exact observations

A regular vorticity belongs to the dense subspace D of W. Its reconstructed
velocity belongs to X. We first approximate in the weaker velocity space H,
then leave a short interval without control. All estimates refer to one
viscosity and one body force.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Metric Filter MeasureTheory
open scoped Topology

variable {W X H E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Transport estimates for a family of vorticities, tested one functional
at a time. Bounds may depend on the target parameter and the test. -/
def TransportBounds (S : ℝ) (Y : ℕ → E →ᵃ[ℝ] W) (z : E → W) : Prop :=
  ∀ p : E, (∃ M : ℝ, ∀ n, ‖Y n p‖ ≤ M) ∧
    ∃ D : Set (W →L[ℝ] ℝ), Dense D ∧
      ∀ φ ∈ D, CellPairingData S (fun n => φ (Y n p)) (φ (z p))

theorem uniform_transport {S : ℝ} (hS : 0 < S) (K : W →L[ℝ] H)
    (hK : IsCompactOperator K) (Y : ℕ → E →ᵃ[ℝ] W) (z : E →ᵃ[ℝ] W)
    (ht : TransportBounds S Y z) (r ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : E) r, ‖K (Y n p) - K (z p)‖ < ε := by
  apply Boundary.uniform_affine
    (fun n => K.toLinearMap.toAffineMap.comp (Y n)) (K.toLinearMap.toAffineMap.comp z)
    _ r ε hε
  intro p
  obtain ⟨⟨M, hb⟩, D, hd, hp⟩ := ht p
  exact velocity_limit K hK (w := fun n => Y n p) (t := z p) hS hb hd
    (fun φ hφ => (hp φ hφ).toPairingData hS)

/-- Fix the number of cycles first. The compression scale can then depend
on this choice. No diagonal bound in the number of cycles enters the proof. -/
theorem write_family {ν b S T : ℝ} {F : ℝ → H}
    (hS : 0 < S) (hb : 0 < b) (hbT : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (K : W →L[ℝ] H) (hK : IsCompactOperator K)
    (Y : ℕ → E →ᵃ[ℝ] W) (z : E →ᵃ[ℝ] W) (ht : TransportBounds S Y z)
    (r : ℝ) (hr : 0 < r) (A : Set H)
    (hv : ∀ n : ℕ, 0 < n → ∃ U : ℝ → C(closedBall (0 : E) r, H),
      (∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ p, U δ p ∈ A) ∧
      ∀ p : ℝ → closedBall (0 : E) r, CompressionBounds ν b S F
        (fun δ => ‖U δ (p δ) - K (Y n (p δ))‖))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : C(closedBall (0 : E) r, H), (∀ p, U p ∈ A) ∧
       ∀ p, ‖U p - K (z p)‖ < ε := by
  have : Nonempty (closedBall (0 : E) r) := ⟨⟨0, mem_closedBall_self hr.le⟩⟩
  obtain ⟨n, hn, hnear⟩ := ((eventually_gt_atTop 0).and
    (uniform_transport hS K hK Y z ht r (ε/2) (half_pos hε))).exists
  obtain ⟨U, hU, hu⟩ := hv n hn
  obtain ⟨δ, hδ, hclose⟩ := (hU.and (uniform_compression hS.le hb hbT hF
    (fun δ p => U δ p) (fun p => K (Y n p)) hu (ε/2) (half_pos hε))).exists
  refine ⟨U δ, hδ, fun p => (norm_sub_le_norm_sub_add_norm_sub _ (K (Y n p)) _).trans_lt ?_⟩
  exact (add_lt_add (hclose p) (hnear p p.property)).trans_eq (add_halves ε)

/-- The affine family of regular vorticities used for a single correction. -/
def regularFamily (D : Submodule ℝ W) (s : D) (R : E →L[ℝ] D) : E →ᵃ[ℝ] W :=
  AffineMap.mk' (fun p => ↑(s + R p)) (D.subtype.comp R.toLinearMap) 0
    (fun p => by simp [vsub_eq_sub, vadd_eq_add, add_comm])

/-- Strong continuity and concatenation on the last, uncontrolled interval. -/
structure FreeEvolution (j : X →L[ℝ] H) (Δ : ℝ) (pre : ℝ → Set H) (A : Set X)
    (free : ℝ → H → X) : Prop where
  smoothing : ∀ τ ∈ Ioo 0 Δ, Continuous (free τ)
  short : ∀ x : X, ContinuousAt
    (fun p : ℝ × X => if p.1 ≤ 0 then p.2 else free p.1 (j p.2)) (0, x)
  join : ∀ τ ∈ Ioo 0 Δ, MapsTo (free τ) (pre τ) A

/-- Abstract boundary reduction. K reconstructs the velocity in X.
Only the composition with the inclusion into H must be compact. -/
theorem endpoint_reduction {ν T Δ : ℝ} {F : ℝ → H}
    (hΔ : 0 < Δ) (hT : Δ < T) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (j : X →L[ℝ] H) (D : Submodule ℝ W) (K : W →L[ℝ] X)
    (hd : DenseRange (K.comp D.subtypeL)) (hk : IsCompactOperator (j.comp K))
    (P : X →L[ℝ] E) (pre : ℝ → Set H) (A : Set X) (free : ℝ → H → X)
    (hf : FreeEvolution j Δ pre A free)
    (cycles : ∀ τ ∈ Ioo 0 Δ, ∀ (s : D) (R : P.range →L[ℝ] D) (r : ℝ), 0 < r →
      ∃ S : ℝ, 0 < S ∧ ∃ Y : ℕ → P.range →ᵃ[ℝ] W,
        TransportBounds S Y (regularFamily D s R) ∧
        ∀ n : ℕ, 0 < n → ∃ U : ℝ → C(closedBall (0 : P.range) r, H),
          (∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ p, U δ p ∈ pre τ) ∧
          ∀ p : ℝ → closedBall (0 : P.range) r,
            CompressionBounds ν (T-τ) S F (fun δ => ‖U δ (p δ) - j (K (Y n (p δ)))‖))
    (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ A, ‖y - x‖ < ε ∧ P y = P x := by
  apply Boundary.terminal_smoothing _ hd j P Δ free pre A hf.smoothing
    (Boundary.short_uniform j free Δ hΔ hf.short) hf.join _ x ε hε
  intro τ hτ s R r hr η hη
  obtain ⟨S, hS, Y, ht, hv⟩ := cycles τ hτ s R r hr
  exact write_family hS (sub_pos.mpr (hτ.2.trans hT)) (sub_le_self T hτ.1.le)
    hF (j.comp K) hk Y (regularFamily D s R) ht r hr (pre τ) hv η hη

end LocalizedBoundary
