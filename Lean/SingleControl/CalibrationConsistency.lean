module
public import SingleControl.CalibrationDelivery
public import SingleControl.PulseDriftLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Consistency of a packet with the physical trace -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

variable {B M K A₀ θ h r R : ℝ} {ψ : ℝ → ℝ} {z : Scalar (interior A)} {w : Wall L}
  {dom : Domain (interior A) Γ} {tube : Tube f A E δ}

variable {c : Arcs (interior A) Γ} {y : Cone.Rough.BoundaryData c} {σ : ℝ}

theorem split_test (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (a : Wall L) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {ε : ℝ → ℝ} (ha : ⇑a =ᵐ[volume.restrict (Ico (0:ℝ) L)] ε)
    (hξ : ContDiff ℝ ∞ ξ) (hw : ∀ x ∈ frontier A, ξ x = 0) :
    (∫ s in Ico (0:ℝ) L, f.normal ξ s * (ψ s+ε s)) =
      (∫ s in Ico (0:ℝ) L, f.normal ξ s * ψ s) +
        wallLoad tube dom a (tube.laplaceTest (hξ.of_le (by simp))) := by
  have hn := (regular_normal f hξ).1
  have hi : IntegrableOn (fun s => f.normal ξ s * ψ s) (Ico (0:ℝ) L) :=
    (hn.mul hψ).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have he := readNormal_test tube dom hξ hw
  have hj : IntegrableOn (fun s => f.normal ξ s * a s) (Ico (0:ℝ) L) :=
    (MeasureTheory.Lp.memLp _ |>.ae_eq he).integrable_mul (Lp.memLp a)
  rw [wallLoad_test tube dom a hξ hw,← integral_add hi hj]
  refine integral_congr_ae ?_
  filter_upwards [ha] with s hs
  rw [mul_add,hs]

def normalized {Ω : Set Plane} (dom : Domain Ω Γ) (z : Scalar Ω) (h : ℝ)
    (v : Scalar Ω) := ⟪recover dom z,recover dom v⟫_ℝ / h

theorem tested_strength (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (align : AlignedFrame f c σ) (hψ : SingleControl.Inlet.Trace c ψ)
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] ψ)
    (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 < R) (hA : 0 < A₀) (M K : ℝ)
    (v : TestSpace (interior A)) :
    ∃ C ≥ 0, ∀ {θ h : ℝ} {z : Scalar (interior A)} {w : Wall L},
      Delivered f A E δ B M K A₀ θ r R h (fullTrace f σ ψ) z w →
      |normalized dom z h v - (functional dom y v + wallLoad tube dom w v)| ≤ C*h := by
  obtain ⟨ξ,hξ,hw,hv⟩ := tube.test_stream dom v
  obtain ⟨C,hC,hc⟩ := calibrated tube hξ
    (fun s => hw _ (by rw [tube.wall]; exact mem_range_self _)) M K hB hr hR hA
  refine ⟨C,hC,?_⟩
  rintro θ h z w ⟨ι,_,ℓ,ρ,e,d,v',a,b,p,Y,W,S,D,F,κ₀,φ,q,g,P,m,hh,he,st,hm,hq,ha⟩
  have hj := hc P m hh he g
  rw [← P.transported st hm hq hξ.continuous,
    split_test tube dom w (align.smooth hψ).continuous ha hξ hw,
    physical_trace align tube dom hψ.off hy hξ hw,hv] at hj
  have hz : ⟪recover dom z,recover dom v⟫_ℝ = -(∫ x in interior A, ξ x * z x) := by
    rw [← hv,tube.packet_sign dom _ hw (EventuallyEq.rfl (f := ⇑z))]
    simp only [mul_comm]
  rw [normalized,hz,div_sub' hh.ne',abs_div,abs_of_pos hh,div_le_iff₀ hh]
  rw [mul_assoc,← sq]
  simpa only [← neg_add,abs_neg,sub_eq_add_neg] using hj

end SingleControl.Calibration
