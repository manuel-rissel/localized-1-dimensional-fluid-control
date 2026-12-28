module
public import Boundary.ReferenceDifference
public import Boundary.EnergySegment
public import Boundary.EnstrophyTransfer

/-!
# Reduction of the last interval to vorticity estimates

The forced velocity exists and is unique in the variational class. This
reduction uses the strong terminal value, vorticity regularity for
strong data and two estimates for the curl of a difference. The first
uses the same force on both trajectories, starting the comparison at an
almost arbitrary time in the second half. In the second, the reference
trajectory is unforced and its initial value is fixed. Only the actual
trajectory retains the prescribed force on the shrinking interval.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
open Metric
variable {Δ : ℝ} {c : Chart Ω Γ} {F : ℝ → H Ω}

namespace Free

/-- The final value is to be estimated by the curl at an intermediate
time. The scalar Z stands for the squared spatial L⁴ norm of the
reference vorticity. No velocity difference bound is assumed. -/
def HalfCurl (ν T Δ : ℝ) (F : ℝ → H Ω) (S : ℝ → Solenoidal Ω → X Ω) : Prop :=
  ∀ d ∈ Ioo 0 Δ, ∀ x : Solenoidal Ω,
  ∀ b : EnergyVelocity Ω ν d x.val (fun t => F (T-d+t)),
    ∃ (Z : ℝ → ℝ) (L : ℝ), MemLp Z 2 (volume.restrict (Ioo (d/2) d)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (d/2) d), 0 ≤ Z t) ∧
      ∀ y ∈ ball x 1, ∀ a : EnergyVelocity Ω ν d y.val (fun t => F (T-d+t)),
      ∀ᵐ t ∂volume.restrict (Ioo (d/2) d),
        ‖curl Ω (S d y - S d x)‖^2 ≤ ‖curl Ω ((a.w-b.w) t)‖^2 +
          L * (∫ s in Ioo (d/2) d, mixed (a.w-b.w) Z s)

/-- For a fixed strong datum, the unforced terminal path Q tends to
the datum in the strong norm. Its vorticity bound is independent of
the length of the final interval. -/
def ShortCurl (ν T Δ : ℝ) (F : ℝ → H Ω) (S : ℝ → Solenoidal Ω → X Ω) : Prop :=
  ∀ x : X Ω, ∃ (Q : ℝ → X Ω) (C L : ℝ), 0 ≤ C ∧ Tendsto Q (𝓝[>] 0) (𝓝 x) ∧
    ∀ d ∈ Ioo 0 Δ, ∀ b : EnergyVelocity Ω ν d (val Ω x) (fun _ => 0),
      val Ω (Q d) = b.U d ∧
      ∃ Z : ℝ → ℝ, MemLp Z 2 (volume.restrict (Ioo 0 d)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 d), 0 ≤ Z t) ∧ (∫ t in Ioo 0 d, (Z t)^2) ≤ C ∧
        ∀ y ∈ ball x 1, ∀ a : EnergyVelocity Ω ν d (val Ω y) (fun t => F (T-d+t)),
          ‖curl Ω (S d (tangent y) - Q d)‖^2 ≤ ‖curl Ω (y-x)‖^2 +
            L * ((‖y-x‖^2 + ∫ t in T-d..T, ‖F t‖^2) +
              ∫ s in Ioo 0 d, mixed (a.w-b.w) Z s)

variable {S : ℝ → Solenoidal Ω → X Ω}

set_option maxHeartbeats 900000 in
omit spatialPair in
theorem stability_of_curl (h : Domain Ω Γ) (hν : 0 < ν) (hT : Δ < T)
    (hf : MemLp F 2 τ) (he : HalfCurl ν T Δ F S) (hs : ShortCurl ν T Δ F S) :
    Stability T Δ F S := by
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  have sol (d : ℝ) (hd : d ∈ Ioo 0 Δ) (x : Solenoidal Ω) :=
    h.exists_energy_velocity hd.1 hν x.val x.property _
      (shift_force hf hd.1.le (hd.2.trans hT).le)
  constructor
  · intro d hd x
    obtain ⟨b⟩ := sol d hd x
    obtain ⟨Z,L,hZ,hpos,hi⟩ := he d hd x b
    have hJ : Ioo (d/2) d ⊆ Icc 0 d :=
      fun _ ht => ⟨(half_pos hd.1).le.trans ht.1.le,ht.2.le⟩
    let B := b.stabilityConstant K
    let C := max B (∫ s in Ioo (d/2) d, (Z s)^2) +
      ‖(reconstruction h.curl_bijective).toContinuousLinearMap‖^2 * (B/ν)
    refine ⟨max C L,?_⟩
    intro y hy
    obtain ⟨a⟩ := sol d hd y
    have hf' := shift_force hf hd.1.le (hd.2.trans hT).le
    have ha := a.free_difference b K hd.1.le hν hJ
      (a.stability b h l hν hf') h.curl_bijective hZ
    exact ha.from_energy hd.1 hpos (hi y hy a)
  · intro x
    obtain ⟨Q,C,L,hC,hQ,hi⟩ := hs x
    refine ⟨Q,max (shortBound h ν T x K C) L,hQ,?_⟩
    intro d hd y hy
    obtain ⟨a⟩ := sol d hd (tangent y)
    obtain ⟨b⟩ := h.exists_energy_velocity hd.1 hν (val Ω x) (val_mem Ω x) (fun _ => 0)
      (memLp_const _)
    obtain ⟨_,Z,hZ,hpos,hZ',hz⟩ := hi d hd b
    have ha := EnergyVelocity.short_difference (x := x) (y := y) a b h l hν hf hd.1.le
      (hd.2.trans hT).le hC hZ hZ'
    exact ha.from_strong hpos (hz y hy a)

end Free

/-- Strong and vorticity assertions proved in Boundary.FinalRegularity. -/
def FinalRegularity (c : Chart Ω Γ) (ν T Δ : ℝ) (F : ℝ → H Ω) : Prop :=
  ∃ S : ℝ → Solenoidal Ω → X Ω,
    (∀ d ∈ Ioo 0 Δ, ∀ x : Solenoidal Ω,
      ∀ a : EnergyVelocity Ω ν d x.val (fun t => F (T-d+t)), val Ω (S d x) = a.U d) ∧
    (∀ d ∈ Ioo 0 Δ, ∀ z : X Ω,
      ∀ a : EnergyVelocity Ω ν d (val Ω z) (fun t => F (T-d+t)), a.CurlRegular c) ∧
    Free.HalfCurl ν T Δ F S ∧ Free.ShortCurl ν T Δ F S

theorem FinalRegularity.interval (hr : FinalRegularity c ν T Δ F) (h : Domain Ω Γ)
    (hν : 0 < ν) (hT : Δ < T) (hf : MemLp F 2 τ) (u₀ : H Ω) :
    FreeIntervalData c ν T Δ u₀ F := by
  obtain ⟨S,hS,hc,he,hs⟩ := hr
  refine ⟨S,Free.stability_of_curl h hν hT hf he hs,?_⟩
  intro d hd z
  have hdT := (hd.2.trans hT).le
  obtain ⟨a⟩ := h.exists_energy_velocity hd.1 hν (val Ω z) (val_mem Ω z) _
    (Free.shift_force hf hd.1.le hdT)
  obtain ⟨r,ht⟩ := a.segment h hf hd.1.le hdT (hc d hd z a)
  exact ⟨r,ht.trans (hS d hd (Free.tangent z) a).symm⟩

end LocalizedBoundary
