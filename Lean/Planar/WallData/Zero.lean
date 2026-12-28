module

public import Planar.WallData.Potential
public import Boundary.WallMaximum

/-! # Independence of the extension of the scalar trace -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

theorem zero_dirichlet : DirichletGraph (0 : Scalar Ω) (0 : H Ω) := by
  refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
  simp

theorem pos_graph (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ)
    (hw : ∀ x ∈ frontier Ω, ψ x ≤ 0) :
    ∃ P, DirichletGraph (Lp.posPart (read dom h.continuous)) P := by
  obtain ⟨P,hP,_⟩ := positive_graph dom.isOpen dom.bounded zero_dirichlet h hw
    (z := read dom h.continuous) (W := read dom (smooth_gradient h).continuous)
    (by filter_upwards [read_ae dom h.continuous,Lp.coeFn_zero ℝ 2 μΩ] with x hx he
        rw [hx,he,Pi.zero_apply,zero_add])
    (by filter_upwards [read_ae dom (smooth_gradient h).continuous,Lp.coeFn_zero Vec 2 μΩ]
          with x hx he
        rw [hx,he,Pi.zero_apply,zero_add])
  exact ⟨P,hP⟩

/-- A smooth function vanishing on the wall belongs to H¹₀. Recover
its actual gradient from the two signed truncations. -/
theorem smooth_zero (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ)
    (hw : ∀ x ∈ frontier Ω, ψ x = 0) {z : Scalar Ω} {W : H Ω}
    (hz : ⇑z =ᵐ[μΩ] ψ) (hW : ⇑W =ᵐ[μΩ] gradient ψ) : DirichletGraph z W := by
  obtain ⟨P,hp⟩ := pos_graph dom h (fun x hx => (hw x hx).le)
  obtain ⟨N,hn⟩ := pos_graph dom h.neg (fun x hx => by simp [hw x hx])
  have he : Lp.posPart (read dom h.continuous) -
      Lp.posPart (read dom h.neg.continuous) = z := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Lp.posPart (read dom h.continuous))
      (Lp.posPart (read dom h.neg.continuous)),Lp.coeFn_posPart (read dom h.continuous),
      Lp.coeFn_posPart (read dom h.neg.continuous),read_ae dom h.continuous,
      read_ae dom h.neg.continuous,hz] with x he h₁ h₂ h₃ h₄ hx
    rw [he,Pi.sub_apply,h₁,h₂,h₃,h₄,hx]
    change max (ψ x) 0 - max (-ψ x) 0 = ψ x
    rcases le_total (ψ x) 0 with hi|hi
    · rw [max_eq_right hi,max_eq_left (neg_nonneg.mpr hi)]; ring
    · rw [max_eq_left hi,max_eq_right (neg_nonpos.mpr hi),sub_zero]
  have hg := hp.sub hn
  rw [he] at hg
  have hd := Lp.ext ((hg.zeroTrace.classical dom.isOpen dom.bounded h hz).trans hW.symm)
  rwa [hd] at hg

theorem sub_gradient {g : Plane → ℝ} (h : ContDiff ℝ ∞ ψ) (k : ContDiff ℝ ∞ g) (x : Plane) :
    gradient (ψ-g) x = gradient ψ x - gradient g x := by
  change gradMap (fderiv ℝ (ψ-g) x) = gradMap (fderiv ℝ ψ x) - gradMap (fderiv ℝ g x)
  rw [fderiv_sub (h.differentiable (by simp) x) (k.differentiable (by simp) x),map_sub]

theorem trace_change {f g : Plane → ℝ} (dom : Domain Ω Γ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (he : EqOn f g (frontier Ω))
    {z : Scalar Ω} {W : H Ω}
    (h : DirichletGraph (z-read dom hf.continuous)
      (W-read dom (smooth_gradient hf).continuous)) :
    DirichletGraph (z-read dom hg.continuous) (W-read dom (smooth_gradient hg).continuous) := by
  let a := read dom hg.continuous - read dom hf.continuous
  let b := read dom (smooth_gradient hg).continuous - read dom (smooth_gradient hf).continuous
  have ht : DirichletGraph a b := by
    apply smooth_zero dom (hg.sub hf) (fun x hx => sub_eq_zero.mpr (he hx).symm)
    · filter_upwards [Lp.coeFn_sub (read dom hg.continuous) (read dom hf.continuous),
        read_ae dom hg.continuous,read_ae dom hf.continuous] with x hx h₁ h₂
      exact hx.trans (by rw [Pi.sub_apply,h₁,h₂])
    · filter_upwards [Lp.coeFn_sub (read dom (smooth_gradient hg).continuous)
        (read dom (smooth_gradient hf).continuous),read_ae dom (smooth_gradient hg).continuous,
        read_ae dom (smooth_gradient hf).continuous] with x hx h₁ h₂
      exact hx.trans (by rw [Pi.sub_apply,h₁,h₂]; exact (sub_gradient hg hf x).symm)
  simpa only [a,b,sub_sub_sub_cancel_right] using h.sub ht

end Planar.WallData
