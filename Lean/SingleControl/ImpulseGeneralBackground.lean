module
public import SingleControl.ImpulseGeneralSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Approximate and limiting background transport -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.AppendixWall (Correction WeakLoad)

variable {A Γ Ω : Set Plane} {B J K T γ : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {Z : Correction J T} {η : Type} [Fintype η]
  {b : ℝ} {F : Load (interior A) T} {x : H (interior A)}
  {v : V (interior A) T →L[ℝ] Load (interior A) T}
  {g : Lp (H (interior A)) 2 (time T)}
  {r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n)}
  {Z₀ : ℝ → H (interior A)}
  {H₀ : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}

theorem off_transport {L₀ : ℝ → Scalar Ω →L[ℝ] H Ω} {Y₀ : ℝ → H Ω}
    {P₀ : V Ω T →L[ℝ] Load Ω T} (hp : Transported P₀ L₀)
    (hl : Multiplies T Y₀ L₀) (hb : 0 ≤ b)
    (hy : ∀ᵐ t ∂volume.restrict (Icc b T), Y₀ t = 0) (u : V Ω T) :
    ∀ᵐ t ∂volume.restrict (Icc b T), P₀ u t = 0 := by
  filter_upwards [hy,ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc_left hb) (hp.zero hl u)] with t ht he
  exact ContinuousLinearMap.ext (he ht)

theorem Sequence.inactive (a : Sequence f r η b x F Z Z₀ g) (hb : 0 ≤ b)
    (n : ℕ) (u : V (interior A) T) :
    ∀ᵐ t ∂volume.restrict (Icc b T), P n u t = 0 := by
  refine off_transport (r n).transport (r n).background hb ?_ u
  filter_upwards [a.off n] with t ht
  rw [ht,zero_smul]

theorem Raw.background_bound {ι : Type} [Fintype ι] {s : ι → Slot}
    {h : ℝ} {G : Load (interior A) T} {P : V (interior A) T →L[ℝ] Load (interior A) T}
    (r : Raw dom Y V₀ T γ h B s l G P) :
    Bounded P (B * ‖curl (interior A)‖) :=
  r.transport.bounded r.background
    ⟨(r.bg.control.smul continuous_const).aestronglyMeasurable,r.speed⟩ r.bg.positive

theorem Sequence.weak_load (a : Sequence f r η b x F Z Z₀ g) : WeakLoad G F :=
  fun H => (H.continuous.tendsto F).comp a.load

def Sequence.totalOp (a : Sequence f r η b x F Z Z₀ g) (n : ℕ) (t : ℝ) :=
  (r n).N t + (a.cell n).effective (r n).σ a.U a.fields (a.weight n) t

theorem Sequence.operators (a : Sequence f r η b x F Z Z₀ g)
    (hv : Transported v H₀) (hy : Multiplies T Z₀ H₀) :
    ∃ P' : ℕ → V (interior A) T →L[ℝ] Load (interior A) T,
    (∀ n, Transported (P' n) (a.totalOp n)) ∧
    (∀ n, DriftDistance (P' n) v (a.error n)) := by
  have he (n) : ∃ P', Transported (T := T) P' (a.totalOp n) :=
    (a.total n).transport (a.bounded n).choose_spec dom.isOpen
  choose P' hp using he
  exact ⟨P',hp,fun n => (hp n).distance hv (a.total n) hy (a.distance n)⟩

end SingleControl.ImpulseGeneral
