module
public import SingleControl.Theorems.JointLimitDirection
import Mathlib.Tactic.Abel

/-! # Realization with per-slot spatial data on the fixed clock -/

@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff


variable {T a b h ρ R s t x κ γ : ℝ} {n : ℕ} {i j : Fin n}
  {σ : Fin n → Pulse.Slot} {f χ : ℝ → ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} {I : Set ℝ}

open SingleControl.Signed (driftTrain wallTrain gamma gamma_smooth gamma_supported)
variable {d M : ℝ} {w : ℝ → ℝ} {am : Fin n → ℝ} {q : Pulse.Slot}
open Planar.ArcControl SingleControl.JointWall
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {g₀ g₁ g' : Signals c T} {L : Type} [TopologicalSpace L]
  {D : K → ℝ → ℝ}

open SingleControl.Mesh
variable {walls : Fin n → Cone.Rough.BoundaryData c} {shape : Fin n → ℝ → ℝ}
  {laws : K → Fin n → Cone.Rough.BoundaryData c} {masks : K → Fin n → ℝ → ℝ}

theorem slot_signals (hw : Calibration.Preparation w) (ha : Cone.Background T T I A)
    (hφ : Inlet.Trace c φ) (hχ : ∀ k i, Measurable (masks k i))
    (h₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] φ)
    (h₁ : ∀ k i, ⇑(laws k i) =ᵐ[Cone.Inlet.ds c] fun y => φ y * masks k i (p.u y))
    (hd : ∀ i, Continuous (fun k => laws k i))
    (ham : ∀ k i x, |masks k i x| ≤ 1) (d : ℝ) :
    ∃ G H J : C(K,Signals c T),
      (∀ k, JointTrace c φ (program T a ρ d σ w (A k)) (G k)) ∧
      (∀ k, ∀ᵐ t ∂time T, J k t ∈ (Cone.Inlet.directions p φ).carrier) ∧
      (∀ k, ∀ᵐ t ∂time T, t ∉ region a ρ I σ w → J k t = 0) ∧
      (∀ k, ∀ᵐ t ∂time T, H k t = level T a ρ d σ (A k) t • q₀) ∧
      (∀ k, ∀ᵐ t ∂time T, (G+J) k t = H k t + addition w σ (laws k) t) := by
  have hu : SmoothFamily (fun k => program T a ρ d σ w (A k)) :=
    program_joint ⟨fun k => (ha.valid k).smooth,ha.joint⟩ hw
  have hv : Continuous (fun z : K × ℝ => normalShift w σ z.2) :=
    (shift_smooth hw σ).continuous.comp continuous_snd
  have hl : Continuous (fun z : K × ℝ => level T a ρ d σ (A z.1) z.2) :=
    (hu.eval.sub hv).congr (fun z => add_sub_cancel_right _ _)
  have he : Continuous (fun z : K × ℝ => (-normalShift w σ z.2) • q₀ +
      addition w σ (laws z.1) z.2) :=
    (hv.neg.smul continuous_const).add (addition_continuous hw hd σ)
  obtain ⟨G,hG⟩ := traces (A := fun k => program T a ρ d σ w (A k)) hφ hu.eval T
  obtain ⟨H,hH⟩ := traces (A := fun k => level T a ρ d σ (A k)) hφ hl T
  obtain ⟨J,hJ,hj⟩ := joint_on_compact (time T) isCompact_Icc
    (ae_restrict_mem measurableSet_Icc) he
  have hH' := fun k => Mesh.signal_one (hH k) h₀
  refine ⟨G,H,⟨J,hJ⟩,hG,?_,?_,hH',?_⟩
  · intro k
    filter_upwards [hj k] with t ht
    change J k t ∈ _
    rw [ht]
    exact slot_direction hφ (hχ k) h₀ (h₁ k) hw (ham k) t
  · intro k
    filter_upwards [hj k] with t ht
    intro hn
    have hc : t ∉ cover w σ := fun h => hn (Or.inr h)
    have hz : normalShift w σ t = 0 :=
      by_contra fun h => hc (shift_support _ _ (subset_tsupport _ h))
    change J k t = 0
    rw [ht,hz,addition_zero hc,neg_zero,zero_smul,add_zero]
  intro k
  filter_upwards [hj k,hH' k,Mesh.signal_one (hG k) h₀,Lp.coeFn_add (G k) (J k)]
    with t ht hh hg he'
  change (G k + J k) t = _
  rw [he',Pi.add_apply,ht,hg,hh,show program T a ρ d σ w (A k) t =
    level T a ρ d σ (A k) t + normalShift w σ t from rfl,add_smul,neg_smul]
  abel



variable {η ε : ℝ} {dom : Domain Ω Γ} {Y : H Ω}
  {Q : Scalar Ω →L[ℝ] Scalar Ω}
  [CompactSpace K] [T2Space K] [CompactSpace L] [T2Space L]

variable (m : Timing T a b h ρ σ)
include m

theorem Timing.slot_trial (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
    (hχ : ∀ k i, Measurable (masks k i)) (h₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] φ)
    (h₁ : ∀ k i, ⇑(laws k i) =ᵐ[Cone.Inlet.ds c] fun y => φ y * masks k i (p.u y))
    (hw : Calibration.Preparation w) (ha : Cone.Background T T I A)
    (hd : ∀ i, Continuous (fun k => laws k i))
    (ham : ∀ k i x, |masks k i x| ≤ 1)
    (hM : 0 ≤ M) (hB : ∀ k t, t ∈ Icc 0 T → |A k t| ≤ M)
    (hr : ρ = R*h) (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (hη : 0 < η) (hε : 0 < ε)
    (hs : 2*(netCost a b κ R w + n*(4*ρ^2)*M) < η/2)
    (hk : Mesh.Kick dom c Y φ Q (-(κ*h)) (κ*h))
    (X : C(L,Solenoidal Ω)) (F : C(L,Reset.Drive Ω T)) :
    ∃ (Z : C(L × K,Scalar Ω)) (g g₀ : C(K,Signals c T)),
      Calibration.Trial dom c Y φ X F A Z η ε ∧
      (∀ k, ∀ᵐ t ∂time T, g₀ k t = level T a ρ (netCost a b κ R w) σ (A k) t • q₀) ∧
      (∀ k, ∀ᵐ t ∂time T, g k t = g₀ k t + addition w σ (laws k) t) ∧
      (∀ l k, ReadsKicked dom Y (X l) (F l)
        (program T a ρ (netCost a b κ R w) σ w (A k)) (g k) (ends σ) Q (Z (l,k))) := by
  let d := netCost a b κ R w
  obtain ⟨G,H,J,hG,hJ,hj,hH,he⟩ := slot_signals (a := a) (ρ := ρ) (laws := laws)
    hw ha hφ hχ h₀ h₁ hd ham d
  have hu := m.valid hw ha d
  have hv := Mesh.realization dom hY hφ hne m.time_pos (half_pos hη) hε X F
    hu G J hG hJ hj (ends σ) m.mono (fun i => ⟨m.inside i,m.free hw I i⟩)
    (mul_nonneg hκ m.step.le) hk
  refine hv.1.elim fun Z hZ => hv.2.elim fun B hBr => ?_
  refine ⟨Z,G+J,H,?_,hH,he,hZ⟩
  refine ⟨n,ends σ,Q,-(κ*h),κ*h,η/2,_,B,G+J,hBr,fun y =>
    m.cancel hr hw (ha.valid y).smooth.continuous κ,?_,hZ⟩
  intro y t
  rw [clamped (hu.valid y) m.time_pos.le t,clamped (ha.valid y) m.time_pos.le t]
  have ht : max 0 (min t T) ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le m.time_pos.le (min_le_right _ _)⟩
  have hi := m.bound hr hw hκ hR (ha.valid y).smooth.continuous hM (hB y) ht
  rw [add_right_comm]
  exact (add_lt_add_left (hi.trans_lt hs) _).trans_le (by linarith)

end SingleControl.Clock
