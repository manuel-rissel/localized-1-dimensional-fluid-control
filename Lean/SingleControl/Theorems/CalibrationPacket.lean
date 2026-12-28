module
public import SingleControl.Theorems.CalibrationTimeWall

/-! # Simultaneous subsequence for the actual calibrated packets -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

variable {B M K A₀ θ h r R : ℝ} {ψ : ℝ → ℝ} {z : Scalar (interior A)} {w : Wall L}
  {dom : Domain (interior A) Γ} {tube : Tube f A E δ}

variable {c : Arcs (interior A) Γ} {y : Cone.Rough.BoundaryData c} {σ : ℝ}


theorem Delivered.wall_profile (d : Delivered f A E δ B M K A₀ θ r R h ψ z w) :
    ∃ Ψ : Wall L, ⇑Ψ =ᵐ[volume.restrict (Ico (0:ℝ) L)] ψ := by
  obtain ⟨ι,_,ℓ,ρ,e,d,v,a,b,p,Y,W,S,D,F,κ₀,φ,q,g,_⟩ := d
  obtain ⟨Ψ,hΨ,_⟩ := wall_vector f.length g.trace g.bounded
  exact ⟨Ψ,hΨ⟩

variable {a b : ℝ}

/-- One subsequence, independent of both the wall test and the moving
amplitude. It gives weak convergence on the full product and the normalized
incoming moments that enter the impulse evolution. -/
theorem incoming_wall_limit (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (align : AlignedFrame f c σ) (hψ : SingleControl.Inlet.Trace c ψ)
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] ψ)
    (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 < R) (hA : 0 < A₀) (hθ : 0 < θ)
    {N : ℕ → ℕ} {h : ℕ → ℝ} {s : ∀ i, Fin (N i) → ℝ} {z : ℕ → Scalar (interior A)}
    (ht : Tendsto h atTop (𝓝[>] 0)) (hn : ∀ᶠ i in atTop, a + N i*h i = b)
    (hs : ∀ᶠ i in atTop, ∀ j, s i j ∈ Ioc (a+h i*j.val) (a+h i*j.val+h i))
    (hd : ∀ᶠ i in atTop, ∃ w, Delivered f A E δ B M K A₀ θ r R (h i) (fullTrace f σ ψ) (z i) w) :
    ∃ (w : ℕ → Wall L) (Ψ e : Wall L) (p : ℕ → ℕ), StrictMono p ∧
      (⇑Ψ =ᵐ[volume.restrict (Ico (0:ℝ) L)] fullTrace f σ ψ) ∧
      (∀ᶠ i in atTop, Delivered f A E δ B M K A₀ θ r R (h i) (fullTrace f σ ψ) (z i) (w i)) ∧
      e ∈ essentialBall L (correctionConstant A₀ M B K r R * θ) ∧
      (∀ v : Wall L, Tendsto (fun i => ⟪w (p i),v⟫_ℝ) atTop (𝓝 ⟪e,v⟫_ℝ)) ∧
      ‖e‖ ≤ correctionConstant A₀ M B K r R * θ * √L ∧
      ∀ {β : ℝ → ℝ} {β' : ℕ → ℝ → ℝ} (hc : Continuous β),
        TendstoUniformlyOn β' β atTop (Icc a b) →
        (∀ ξ : WallSpaceTime (volume.restrict (Ioc a b)) L,
          Tendsto (fun i => ⟪heldWall a b (h (p i)) (s (p i)) (β' i) (Ψ + w (p i)),ξ⟫_ℝ) atTop
            (𝓝 ⟪wallTensor ((windowCoefficient_mem a b hc).toLp _) (Ψ + e),ξ⟫_ℝ)) ∧
        ∀ v τ,
      Tendsto (fun i => ∑ j, if s (p i) j ≤ τ then
        ⟪recover dom (β' i (s (p i) j) • z (p i)),recover dom v⟫_ℝ else 0) atTop
        (𝓝 (∫ t in Ioc a b ∩ Iic τ, β t *
          (functional dom y v + wallLoad tube dom e v))) := by
  obtain ⟨w,e,p,hp,hw,hess,hweak,he,hq⟩ := normalized_weak_subsequence tube dom align hψ hy hB hr hR hA hθ ht hd
  obtain ⟨n,hₙ⟩ := hw.exists
  obtain ⟨Ψ,hΨ⟩ := Delivered.wall_profile hₙ
  refine ⟨w,Ψ,e,p,hp,hΨ,hw,hess,hweak,he,?_⟩
  intro β β' hc hu
  refine ⟨heldWall_weak (s := fun i => s (p i)) (N := N ∘ p)
    (ht.comp hp.tendsto_atTop) (hp.tendsto_atTop.eventually hn)
    (hp.tendsto_atTop.eventually hs) hc hu Ψ
    (hp.tendsto_atTop.eventually (hw.mono fun _ hi => Delivered.bound hi)) hweak,?_⟩
  intro v τ
  exact incoming_prefix dom (s := fun i => s (p i)) (N := N ∘ p) (z := z ∘ p)
    (ht.comp hp.tendsto_atTop) (hp.tendsto_atTop.eventually hn)
    (hp.tendsto_atTop.eventually hs) hc hu (hq v) τ

end SingleControl.Calibration
