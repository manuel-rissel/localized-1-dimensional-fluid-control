module

public import SingleControl.CollarTranslate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A positive lower bound for every smoothing-window integral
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

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : Signed.OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}


variable {ψ φ : ℝ → ℝ}

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

open Signed MeasureTheory
variable {χ : ℝ → ℝ} {k : ℤ} {K₀ : Set ℝ}

theorem length_segment (a b : ℝ) : volume.real (uIcc a b) = |b-a| := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h,Real.volume_real_Icc_of_le h,abs_of_nonneg (sub_nonneg.mpr h)]
  rw [uIcc_of_ge h,Real.volume_real_Icc_of_le h,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr h)]

theorem region_inside (hθ : 0 < θ) (hL : θ + c.L < L)
    (hk : meshCell h k ⊆ Ioo B.low B.high) (i : Inlet.Fibre p t) :
    cellRegion θ B h i k ⊆ Ico 0 L := by
  rintro _ ⟨v,hv,rfl⟩
  exact Ioo_subset_Ico_self (branch_mem hθ hL (hk hv) i)

theorem cell_plateau (a : Aligned f c θ) (hh : 0 < h) (ht : 0 < τ)
    (ha : τ < Real.pi) (hχ : ShapeJet χ τ M) (hk : meshCell h k ⊆ Ioo B.low B.high)
    (i : Inlet.Fibre p t) :
    let v := meshLevel h k
    let H := Aligned.branch θ B i
    uIcc (H v) (H (v+τ/2*h)) ⊆ cellRegion θ B h i k ∩
      {s | cellWindow f θ p χ h k s = 1} := by
  intro v H
  have hi : Icc v (v+τ/2*h) ⊆ meshCell h k := by
    intro x hx
    apply near_cell hh ha
    change |x-v| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2,mul_pos ht hh]
  have hsub := hi.trans hk
  have hp : v ≤ v+τ/2*h := le_add_of_nonneg_right (by positivity)
  have hc := (isPreconnected_Icc.image H (branch_cont B i hsub θ)).ordConnected
  have hs := hc.uIcc_subset (mem_image_of_mem H (left_mem_Icc.mpr hp))
    (mem_image_of_mem H (right_mem_Icc.mpr hp))
  intro s hs₀
  obtain ⟨x,hx,rfl⟩ := hs hs₀
  refine ⟨mem_image_of_mem _ (hi hx),?_⟩
  change cellWindow f θ p χ h k (Aligned.branch θ B i x) = 1
  rw [cellWindow,branch_value a (hsub hx),tileWindow]
  apply hχ.unit
  change |(x-v)/h| ≤ _
  rw [abs_div,abs_of_pos hh,abs_of_nonneg (sub_nonneg.mpr hx.1),div_le_iff₀ hh]
  linarith [hx.2]

theorem cell_lower (a : Aligned f c θ) (hθ : 0 < θ) (hL : θ + c.L < L)
    (hh : 0 < h) (ht : 0 < τ) (ha : τ < Real.pi) (hχ : ShapeJet χ τ M)
    (hN : 0 < N) (hj : Jet (fullTrace f θ p.u) 1 N)
    (hk : meshCell h k ⊆ Ioo B.low B.high) (i : Inlet.Fibre p t) :
    (τ/2/N)*h ≤ ∫ s in cellRegion θ B h i k, cellWindow f θ p χ h k s := by
  let v := meshLevel h k
  let H := Aligned.branch θ B i
  let S := uIcc (H v) (H (v+τ/2*h))
  have h₀ : v ∈ meshCell h k := level_center hh k
  have h₁ : v+τ/2*h ∈ meshCell h k := by
    apply near_cell hh ha
    change |v+τ/2*h-v| ≤ _
    rw [add_sub_cancel_left,abs_of_pos (by positivity : 0 < τ/2*h)]
    linarith [mul_pos ht hh]
  have he := hj.diff (H (v+τ/2*h)) (H v)
  unfold H at he
  rw [branch_value a (hk h₁),branch_value a (hk h₀),add_sub_cancel_left,
    abs_of_pos (by positivity : 0 < τ/2*h)] at he
  have h₂ : (τ/2/N)*h ≤ volume.real S := by
    unfold S
    rw [length_segment,div_mul_eq_mul_div,div_le_iff₀ hN,mul_comm _ N]
    exact he
  have hpl := cell_plateau a hh ht ha hχ hk i
  have hi : IntegrableOn (cellWindow f θ p χ h k) (cellRegion θ B h i k) := by
    have hc : Continuous (cellWindow f θ p χ h k) :=
      hχ.jet.smooth.continuous.comp ((hj.smooth.continuous.sub continuous_const).div_const h)
    exact hc.integrableOn_Icc.mono_set ((region_inside hθ hL hk _).trans Ico_subset_Icc_self)
  have h₃ := setIntegral_mono_set (s := S) hi
    (Eventually.of_forall (fun x => (hχ.range _).1))
    (Eventually.of_forall fun _ hx => (hpl hx).1)
  rw [setIntegral_congr_fun measurableSet_uIcc (g := fun _ => 1)
    (fun x hx => (hpl hx).2),setIntegral_const,smul_eq_mul,mul_one] at h₃
  exact h₂.trans h₃

end SingleControl.CollarWave
