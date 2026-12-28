module
public import SingleControl.Theorems.ZeroTraceTransport
public import SingleControl.AwayBarrier
import SingleControl.SignedTraces

/-! # Signed time through zero

The duration is the absolute value of the signed time. The direction
is reversed when the time is negative. Continuity is needed only for
their product, so a zero duration need not be removed from the list.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.ZeroTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ α : ℝ → ℝ} {T M : ℝ}
    {l : VelocityInterpolation Ω M} {g : Signals c T}
    {w : V Ω T} {U : ℝ → H Ω}

open SingleControl.Reversal
variable {q : ℝ → ℝ} {s : Switched.Stream}

theorem scaled_stream (hs : Weighted p q s) (r : ℝ) :
    Weighted p (r • q) ⟨r • s.ψ,s.smooth.const_smul r⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change planarLap (r • s.ψ) x = 0
    rw [lap_scale r s.smooth,show planarLap s.ψ x = 0 from hs.1 x hx,mul_zero]
  · intro y hy
    change (r • s.ψ) (c.ξ y) = _
    rw [Pi.smul_apply,hs.2.1 y hy,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  intro x hx h
  change (r • s.ψ) x = 0
  rw [Pi.smul_apply,hs.2.2 x hx h,smul_zero]

theorem scaled_field (s : Switched.Stream) (r : ℝ) :
    Extension.field (r • s.ψ) = r • Extension.field s.ψ := by
  funext x
  simp [Extension.field,fderiv_const_smul (s.smooth.differentiable (by simp) x),Prod.smul_mk]

def orientation (t : ℝ) : ℝ := if t < 0 then -1 else 1

theorem abs_orientation (t : ℝ) : |t| * orientation t = t := by
  unfold orientation
  split
  · next h => rw [abs_of_neg h,mul_neg_one,neg_neg]
  · next h => rw [abs_of_nonneg (le_of_not_gt h),mul_one]

theorem signed_leg (hφ : Inlet.Trace c φ)
    (ha : Reflection.AvailableList dom c Y φ (fun _ : Fin 1 => q))
    (hq : ContDiff ℝ ∞ q) (hp : tsupport q ⊆ Ioo 0 c.L)
    (hs : Weighted p q s) (t : ℝ) :
    ∃ g : Leg dom p Y φ, g.duration = |t| ∧
      EqOn g.Z (orientation t • (-Extension.field s.ψ)) (closure Ω) := by
  have hd : Direction dom p Y φ (orientation t • q) := .available q hq hp ha _
  obtain ⟨g,hg,ht⟩ := hd.leg hφ (abs_nonneg t)
  have hw := g.trace
  rw [hg] at hw
  have he := Signed.field_unique dom hw (scaled_stream hs (orientation t))
  refine ⟨g,ht,fun x hx => ?_⟩
  rw [g.agrees hx,Pi.neg_apply,he hx]
  change -Extension.field (orientation t • s.ψ) x = _
  rw [scaled_field,Pi.smul_apply,Pi.smul_apply,Pi.neg_apply,smul_neg]

theorem signed_family {A : Type} [TopologicalSpace A] (hφ : Inlet.Trace c φ)
    (q : A → ℝ → ℝ) (t : A → ℝ)
    (ha : ∀ i, Reflection.AvailableList dom c Y φ (fun _ : Fin 1 => q i))
    (hq : ∀ i, ContDiff ℝ ∞ (q i)) (hp : ∀ i, tsupport (q i) ⊆ Ioo 0 c.L)
    (ht : Continuous t) (s : A → Switched.Stream) (hw : ∀ i, Weighted p (q i) (s i))
    (hj : Continuous (fun z : A × closure Ω => Extension.field (s z.1).ψ z.2)) :
    ∃ G : A → Leg dom p Y φ, family G ∧ ∀ i, (G i).duration = |t i| ∧
      EqOn (G i).Z (orientation (t i) • (-Extension.field (s i).ψ)) (closure Ω) := by
  choose G hG he using fun i => signed_leg hφ (ha i) (hq i) (hp i) (hw i) (t i)
  refine ⟨G,?_,fun i => ⟨hG i,he i⟩⟩
  refine ((ht.comp continuous_fst).smul hj).congr ?_
  intro z
  change t z.1 • Extension.field (s z.1).ψ z.2 = _
  rw [hG,he z.1 z.2.property,Pi.smul_apply,Pi.neg_apply,smul_neg (orientation _),neg_neg,smul_smul,
    abs_orientation]

end SingleControl.Theorems.ZeroTrace
