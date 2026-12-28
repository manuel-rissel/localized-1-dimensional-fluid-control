module
public import SingleControl.CalibrationCluster
public import SingleControl.CalibrationTimePacket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A single transported packet and its full-wall error -/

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

/-- A passive packet and a measure-preserving motion, with a single
correction density for every test. The end time may be chosen freely. -/
def Delivered (f : Frame L) (A E : Set Plane) (δ B M K A₀ θ r R h : ℝ)
    (ψ : ℝ → ℝ) (z : Scalar (interior A)) (w : Wall L) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ℓ ρ e d : ℝ) (v : ι → ℝ) (a : ι → ℝ → ℝ)
    (b : ℝ → ℝ) (p : Preparation b) (Y : Plane → Plane) (W : Flow)
    (S D : Set Plane) (F : Plane → Plane) (κ₀ φ : ℝ → ℝ) (q : Scalar (interior A))
    (g : Tiles L ℓ r R A₀ p v a κ₀ ψ φ),
    Packet f A E δ Y p B K θ ℓ ρ e v a W ∧ Selection f A S F θ ℓ ρ M a κ₀ ∧
    0 < h ∧ ℓ = A₀*h ∧ Motion.Step (interior A) S D F d ∧ Motion.Moves S D F q z ∧
    ⇑q =ᵐ[volume.restrict (interior A)] W e ∧
    ⇑w =ᵐ[volume.restrict (Ico (0:ℝ) L)] correction f S F W δ e g

theorem delivery {ι : Type} [Fintype ι] {ℓ ρ e : ℝ} {v : ι → ℝ} {a : ι → ℝ → ℝ}
    {b : ℝ → ℝ} {p : Preparation b} {Y : Plane → Plane} {W : Flow}
    {S D : Set Plane} {F : Plane → Plane} {κ₀ φ : ℝ → ℝ} {q : Scalar (interior A)}
    (P : Packet f A E δ Y p B K θ ℓ ρ e v a W) (m : Selection f A S F θ ℓ ρ M a κ₀)
    (g : Tiles L ℓ r R A₀ p v a κ₀ ψ φ) (hh : 0 < h) (he : ℓ = A₀*h)
    (st : Motion.Step (interior A) S D F d) (hm : Motion.Moves S D F q z)
    (hq : ⇑q =ᵐ[volume.restrict (interior A)] W e) :
    ∃ w, Delivered f A E δ B M K A₀ θ r R h ψ z w := by
  obtain ⟨w,hw,_⟩ := wall_vector f.length (measured_correction g P m)
    (fun _ hs => correction_bound g P m hs)
  exact ⟨w,ι,_,ℓ,ρ,e,d,v,a,b,p,Y,W,S,D,F,κ₀,φ,q,g,P,m,hh,he,st,hm,hq,hw⟩

theorem Delivered.bound (d : Delivered f A E δ B M K A₀ θ r R h ψ z w) :
    ‖w‖ ≤ correctionConstant A₀ M B K r R * θ * √L := by
  obtain ⟨ι,_,ℓ,ρ,e,d,v,a,b,p,Y,W,S,D,F,κ₀,φ,q,g,P,m,_,_,_,_,_,hw⟩ := d
  obtain ⟨y,hy,hb⟩ := wall_vector f.length (measured_correction g P m)
    (fun _ hs => correction_bound g P m hs)
  rwa [show w = y from Lp.ext (hw.trans hy.symm)]

theorem delivered_bounds (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hB : 0 ≤ B) (hθ : 0 < θ) (hA : 0 < A₀) (M : ℝ) :
    ∃ N ≥ 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {ψ : ℝ → ℝ} {z : Scalar (interior A)} {w : Wall L}
      {K r R : ℝ}, Delivered f A E δ B M K A₀ θ r R h ψ z w →
      PhysicalBounds dom (θ^6 * (A₀*h)) N z := by
  obtain ⟨_,_,N,hN,hn⟩ := packet_estimates tube dom hB hθ M
  have ht : Tendsto (fun h => θ^6 * (A₀*h)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (((tendsto_id (x := 𝓝 (0:ℝ))).const_mul A₀).const_mul (θ^6)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_pos (by positivity) (mul_pos hA hh)
  refine ⟨N,hN,?_⟩
  filter_upwards [ht.eventually hn] with h hh
  rintro ψ z w K r R ⟨ι,_,ℓ,ρ,e,d,v,a,b,p,Y,W,S,D,F,κ₀,φ,q,g,P,m,_,he,st,hm,hq,_⟩
  have hr := P.radius
  subst ℓ ρ
  exact (hh P).2 m.moves st hm hq

end SingleControl.Calibration
