module
public import SingleControl.Theorems.CalibrationWeak

/-! # A common weak limit for the wall corrections and normalized packet tests -/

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


theorem Delivered.essential (d : Delivered f A E δ B M K A₀ θ r R h ψ z w) :
    w ∈ essentialBall L (correctionConstant A₀ M B K r R * θ) := by
  obtain ⟨ι,_,ℓ,ρ,e,d,v,a,b,p,Y,W,S,D,F,κ₀,φ,q,g,P,m,_,_,_,_,_,hw⟩ := d
  filter_upwards [hw,ae_restrict_mem measurableSet_Ico] with t ht ht'
  rw [ht]
  exact correction_bound g P m ht'

theorem normalized_weak_subsequence (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (align : AlignedFrame f c σ) (hψ : SingleControl.Inlet.Trace c ψ)
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] ψ)
    (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 < R) (hA : 0 < A₀) (hθ : 0 < θ)
    {h : ℕ → ℝ} {z : ℕ → Scalar (interior A)}
    (hh : Tendsto h atTop (𝓝[>] 0))
    (hd : ∀ᶠ i in atTop, ∃ w, Delivered f A E δ B M K A₀ θ r R (h i) (fullTrace f σ ψ) (z i) w) :
    ∃ (w : ℕ → Wall L) (e : Wall L) (p : ℕ → ℕ), StrictMono p ∧
      (∀ᶠ i in atTop, Delivered f A E δ B M K A₀ θ r R (h i) (fullTrace f σ ψ) (z i) (w i)) ∧
      e ∈ essentialBall L (correctionConstant A₀ M B K r R * θ) ∧
      (∀ v : Wall L, Tendsto (fun i => ⟪w (p i),v⟫_ℝ) atTop (𝓝 ⟪e,v⟫_ℝ)) ∧
      ‖e‖ ≤ correctionConstant A₀ M B K r R * θ * √L ∧
      ∀ v, Tendsto (fun i => normalized dom (z (p i)) (h (p i)) v) atTop
        (𝓝 (functional dom y v + wallLoad tube dom e v)) := by
  classical
  let Q := fun i => Delivered f A E δ B M K A₀ θ r R (h i) (fullTrace f σ ψ) (z i)
  let w := fun i => if h : ∃ w, Q i w then h.choose else 0
  have hw : ∀ᶠ i in atTop, Q i (w i) := by
    filter_upwards [hd] with i hi
    change ∃ w, Q i w at hi
    simpa only [w,dite_eq_left hi] using hi.choose_spec
  obtain ⟨e,p,hp,he,hq⟩ := wall_weak_subsequence w
    (hw.mono fun _ hi => Delivered.bound hi)
  have he' := essentialBall_weak (w := fun i => w (p i))
    (hp.tendsto_atTop.eventually (hw.mono fun _ hi => Delivered.essential hi)) hq
  exact ⟨w,e,p,hp,hw,he',hq,he,normalized_limit tube dom align hψ hy hB hr hR hA hθ
    (hh.comp hp.tendsto_atTop) (hp.tendsto_atTop.eventually hw) (fun v => hq (readNormal tube dom v))⟩

end SingleControl.Calibration
