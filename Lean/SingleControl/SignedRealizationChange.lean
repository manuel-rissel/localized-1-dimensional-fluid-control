module
public import SingleControl.SignedRealizationArclength

/-! # Integral transport by either affine isometry -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}

variable {ψ φ : ℝ → ℝ}

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

open Signed MeasureTheory
variable {χ : ℝ → ℝ} {k : ℤ} {K₀ : Set ℝ}

theorem signed_integral (S : Set ℝ) (hS : MeasurableSet S) (r d : ℝ)
    (hr : r = 1 ∨ r = -1) (h : ∀ x ∈ S, ψ (r*x+d) = φ x) :
    (∫ x in (fun y => r*y+d) '' S, ψ x) = ∫ x in S, φ x := by
  have aux (e : ℝ ≃ᵐ ℝ) (he : MeasurePreserving e) (h₁ : ∀ x, e x = r*x+d) :
      (∫ x in (fun y => r*y+d) '' S, ψ x) = ∫ x in S, φ x := by
    have h' := setIntegral_map_equiv (μ := volume) e ψ (e '' S)
    rw [he.map_eq,preimage_image_eq _ e.injective] at h'
    rw [← (show (e : ℝ → ℝ) = fun y => r*y+d from funext h₁)]
    exact h'.trans (setIntegral_congr_fun hS (fun x hx => by rw [h₁]; exact h x hx))
  rcases hr with rfl|rfl
  · exact aux (MeasurableEquiv.addRight d) (measurePreserving_add_right volume d)
      (fun x => by rw [one_mul]; rfl)
  · exact aux ((MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addRight d))
      ((measurePreserving_add_right volume d).comp (Measure.measurePreserving_neg volume))
      (fun x => by rw [neg_one_mul]; rfl)

theorem translated_branch [Live I B j U] (q : Window B U u) (e : Persistent dom B F U)
    (hi : (q.data e j).C i) (hK : K ⊆ q.levels) (θ : ℝ) :
    Aligned.branch θ B i '' K =
      (fun y => copySign B j i u * y + (Aligned.branch θ B i u - copySign B j i u * Aligned.branch θ B j u)) ''
        (Aligned.branch θ B j '' K) := by
  rw [image_image]
  exact image_congr fun v hv => copy_shift q e θ hi (hK hv)

theorem integral_branch [Live I B j U] (q : Window B U u) (e : Persistent dom B F U)
    (hi : (q.data e j).C i) (hK : K ⊆ q.levels) (hm : MeasurableSet K)
    (h : ∀ v ∈ K, ψ (Aligned.branch θ B i v) = φ (Aligned.branch θ B j v)) :
    (∫ x in Aligned.branch θ B i '' K, ψ x) = ∫ x in Aligned.branch θ B j '' K, φ x := by
  rw [translated_branch q e hi hK]
  obtain ⟨d,hd⟩ := (stable_window e q j).rigid ((class_eq e q).mp hi)
  apply signed_integral _ (branch_measured B j (hK.trans (q.sub.trans e.inside)) θ hm) _ _ hd.orientation
  rintro _ ⟨v,hv,rfl⟩
  rw [← copy_shift q e θ hi (hK hv)]
  exact h v hv

theorem cell_copy [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hp : tsupport ψ ⊆ B.a j '' q.levels) (hk : K ⊆ q.levels)
    (G : LevelGrid K₀ K h) (hi : (q.data e j).C i) (hcell : k ∈ G.cells) (χ : ℝ → ℝ) :
    (∫ s in cellRegion θ B h i k, cellWindow f θ p χ h k s) =
      (∫ s in cellRegion θ B h j k, cellWindow f θ p χ h k s) ∧
    (∫ s in cellRegion θ B h i k, testTrace f θ dom B F j u ψ s) =
      copySign B j i u * (∫ s in cellRegion θ B h j k, testTrace f θ dom B F j u ψ s) := by
  have hj := (G.keep _ hcell).trans hk
  rw [← integral_const_mul]
  constructor <;> apply integral_branch q e hi hj measurableSet_Ico <;> intro v hv
  · have ht := e.inside (q.sub (hj hv))
    rw [cellWindow,cellWindow,branch_value a ht,branch_value a ht]
  rw [(copy_values q e a hp i (hj hv)).1 hi,
    (copy_values q e a hp j (hj hv)).1 (q.primary e j),copy_self q e j,one_mul]

end

end SingleControl.SignedRealization
