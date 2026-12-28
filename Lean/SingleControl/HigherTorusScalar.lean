module
public import SingleControl.HigherTorusConverse

/-! Physical boundedness at every integer Sobolev order with L¹ time loads. -/

@[expose] public noncomputable section
namespace SingleControl.HigherTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations.Registry
open Planar.Linearised Planar.Linearised.Periodic
open RealSmoothSobolev (Space)
open SingleControl.HigherEuler
open scoped Topology Interval ContDiff InnerProductSpace
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
local notation "I" => Time S
variable {m : ℕ} {g : ℝ → Scalar} {x : Scalar} {w : Time S → Scalar} {s t : Time S}

def Forced (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Scalar) (g : ℝ → Scalar), Regular m x → IntegrableHs S m g →
    ∃ W : C(I × I,Scalar), ContinuousHs m W ∧ (∀ s, W (s,s) = x) ∧
      (∀ s, Weak A x g s (fun t => W (s,t))) ∧
      (∀ s t : I, s ≤ t → hsNorm m (encode (W (s,t))) ≤
        C * (hsNorm m (encode x) + ∫ r in (s:ℝ)..(t:ℝ), hsNorm m (encode (g r)))) ∧
      ∀ s w, Weak A x g s w → ∀ t, w t = W (s,t)

theorem forced_of_operators (m : ℕ) : Forced A m := by
  refine ⟨A.bound m,mul_nonneg (Real.exp_pos _).le (A.transport m).nonneg,
    fun x g hx hg => ?_⟩
  have hi := source_integrable hg
  obtain ⟨b,hb,he⟩ := hg
  let V := solution A hx hb
  let W : C(I × I,Scalar) := ⟨_,(scalar m).continuous.comp V.continuous⟩
  have hw := solution_mild A hx hb he
  exact ⟨W,continuousHs_of_lift V (fun _ => rfl),fun s => (hw s).initial A.flow.laws,
    fun s => weak_of_mild A hi (hw s),estimate_Hs A hx hb he,fun s w h =>
      congrFun (((weak_iff A hi).mp h).unique (hw s))⟩

theorem forced (hS : 0 ≤ S) (h : SmoothPath S Y) (hd : Solenoidal S Y) :
    ∃ A : Operators S Y, ∀ m : ℕ, Forced A m := by
  obtain ⟨A⟩ := moving_operators hS h hd
  exact ⟨A,forced_of_operators A⟩

end SingleControl.HigherTorus
