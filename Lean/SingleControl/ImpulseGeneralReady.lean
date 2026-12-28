module
public import SingleControl.ImpulseGeneralBackground
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Verification on all sufficiently fine physical meshes -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.Calibration (Cut Grid derivative integrated signedSamples fresh shifted)
open SingleControl.AppendixWall (Correction correction correction_ae WeakLoad)
open SingleControl.Calibration (Wall wallLoad wallLoad_test)

section
variable {A Γ : Set Plane} {B C D K L N T γ β : ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K}

def Ready.cut {ι : Type} [Fintype ι] {s : ι → Slot}
    {h : ℝ} {G : Load (interior A) T} {P : V (interior A) T →L[ℝ] Load (interior A) T}
    {r : Raw dom Y V₀ T γ h B s l G P} (a : Ready r β C D L N) :=
  a.estimates.toCut a.sampled

end

variable {A E Γ : Set Plane} {B C D J K L N T γ δ β : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
variable {Z : Correction J T}
variable {η : Type} [Fintype η]
variable {b W : ℝ} {F : Load (interior A) T}
    {x : H (interior A)} {v : V (interior A) T →L[ℝ] Load (interior A) T}
    {g : Lp (H (interior A)) 2 (time T)}
variable {r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n)}
    {Z₀ : ℝ → H (interior A)}
variable {H₀ : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}

theorem Sequence.displaced (a : Sequence f r η b x F Z Z₀ g)
    (y : ∀ n, Ready (r n) β C D L N) :
    Displaced (q := fun n => (y n).cut) a.fields a.weight a.cap := by
  refine ⟨a.nonneg,a.bound,fun n i => ((r n).motion i).S,fun n i => ((r n).motion i).D,
    fun n i => ((r n).motion i).F,fun n => B*h n,?_,?_,a.shift⟩
  · exact fun n i => ((r n).motion i).step
  · exact fun n i => ((r n).motion i).old_move

theorem Sequence.ready_terminal (a : Sequence f r η b x F Z Z₀ g)
    (tube : Tube f A E δ) (y : ∀ n, Ready (r n) β C D L N) (hl : 0 ≤ L)
    (htan : x ∈ Solenoidal (interior A)) (hb : 0 < b) (hT : b < T)
    (hv : Transported v H₀) (hy : Multiplies T Z₀ H₀) (hB : Bounded v W)
    (h₂ : ∀ u, BodyOnly b (F + correction tube dom T Z + v u) g) :
    Terminal l x (F + correction tube dom T Z) v (fun n => (r n).U T) := by
  let P' := (a.operators hv hy).choose
  have hp : ∀ n, Transported (P' n) (a.totalOp n) := (a.operators hv hy).choose_spec.1
  have hd : ∀ n, DriftDistance (P' n) v (a.error n) := (a.operators hv hy).choose_spec.2
  exact prepared_terminal (q := fun n => (y n).cut) (U := a.U)
    tube hl (fun n => (y n).prepared) a.cell a.scale a.step a.packet a.weak
    (a.displaced y) (fun _ => a.acts) (fun n => (r n).transport) hp
    (fun _ => Eventually.of_forall fun _ => rfl) a.start hd a.strong a.weak_load
    htan hb hT hB a.force a.free h₂ a.last (fun n => a.inactive hb.le n _)

theorem Sequence.prepared_tail (a : Sequence f r η b x F Z Z₀ g)
    (tube : Tube f A E δ) (hY : ContDiff ℝ ∞ Y) (hB : 0 < B)
    (hT : 0 ≤ T) (hγ : γ ∈ Ioc (0:ℝ) 1) :
    ∃ β C D L N k, 0 ≤ L ∧ ∀ n : ℕ, Nonempty (Ready (r (n+k)) β C D L N) := by
  obtain ⟨X₁,h₁⟩ := (Metric.isBounded_range_of_tendsto _ a.start).exists_norm_le
  obtain ⟨X₂,h₂⟩ := (Metric.isBounded_range_of_tendsto _ a.load).exists_norm_le
  have h₀ : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨a.scale,Eventually.of_forall fun n => (a.cell n).step⟩
  obtain ⟨β,C,D,L,N,hl,_,he⟩ := fine tube dom hY V₀ hB hT hγ
    (mul_nonneg hB.le (norm_nonneg (curl (interior A)))) (max X₁ X₂) K
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h₀.eventually he)
  exact ⟨β,C,D,L,N,k,hl,fun n => hk (n+k) (Nat.le_add_left k n)
    (r (n+k)) (r (n+k)).background_bound
    ((h₁ _ (mem_range_self (n+k))).trans (le_max_left _ _))
    ((h₂ _ (mem_range_self (n+k))).trans (le_max_right _ _))⟩

end SingleControl.ImpulseGeneral
