module
public import SingleControl.HigherTorusRough
public import SingleControl.HigherEulerBalance
public import Planar.Linearised.Torus.Eulerian

/-! Differentiating an H¹ test in a co-moving frame. Both summands are
L² classes and strong operator continuity suffices. -/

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
open RealSobolevScale (lower lower_ofSmooth)
open RealSmoothSobolev (ofSmooth ofSmooth_dense)

theorem scalar_dense : DenseRange (scalar 1) := by
  intro x
  have hx : Regular 0 x := ControlFoundations.SobolevNorm.memHs_zero (encode x)
  rw [← hx.scalar_up]
  refine closure_mono ?_ (mem_closure_image (scalar 0).continuous.continuousAt (ofSmooth_dense 0 hx.up))
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  exact ⟨ofSmooth 1 v,by rw [← scalar_lower 0 1 (Nat.le_succ 0),lower_ofSmooth]⟩

theorem frame_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Kernel S E) (b t : I) {φ : I → E} {v z : E}
    (hd : HasDerivWithinAt (fun r => φ (U.clip r)) v (Icc 0 S) t)
    (hf : HasDerivWithinAt (fun r => U.op b (U.clip r) (φ t)) (U.op b t z) (Icc 0 S) t) :
    HasDerivWithinAt (frame U b φ) (U.op b t (v + z)) (Icc 0 S) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hc : Tendsto U.clip (𝓝[Icc 0 S \ {(t : ℝ)}] (t : ℝ)) (𝓝 t) := by
    simpa only [U.clip_eq] using
      (U.clip_continuous.continuousWithinAt (s := Icc 0 S \ {(t : ℝ)}) (x := (t : ℝ))).tendsto
  have ht := U.strong.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x := b)).prodMk_nhds hc).prodMk_nhds hd)
  have hu : HasDerivWithinAt (fun r => U.op b (U.clip r) (φ (U.clip r) - φ t))
      (U.op b t v) (Icc 0 S) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    rw [show slope (fun r => U.op b (U.clip r) (φ (U.clip r) - φ t)) (t:ℝ) =
      (fun r => (r - (t:ℝ))⁻¹ • U.op b (U.clip r) (φ (U.clip r) - φ t)) by
      funext r; rw [slope_def_module,U.clip_eq,sub_self,map_zero,sub_zero] ]
    simpa only [Function.comp_def,slope_def_module,map_smul,U.clip_eq,sub_self,map_zero,sub_zero]
      using! ht
  rw [map_add]
  unfold frame
  simpa only [Pi.add_def,map_sub,sub_add_cancel] using hu.add hf

def Tests (P : I → Space 1) (d : I → Scalar) : Prop :=
  Continuous P ∧ Continuous d ∧ ∀ t : I, HasDerivWithinAt
    (fun r => scalar 1 (P (A.flow.transport.clip r))) (d t) (Icc 0 S) t

def test (P : I → Space 1) (r : I) := scalar 1 (P r)
def material (P : I → Space 1) (d : I → Scalar) (r : I) :=
  d r + scalar 0 (A.advection 0 r (P r))

variable {P : Time S → Space 1} {d : Time S → Scalar}

theorem test_derivative (hp : Tests A P d) (b t : I) :
    HasDerivWithinAt (frame A.flow.transport b (test P))
      (A.flow.transport.op b t (material A P d t)) (Icc 0 S) t := by
  refine frame_derivative A.flow.transport b t (φ := test P) (v := d t)
    (z := scalar 0 (A.advection 0 t (P t))) (hp.2.2 t) ?_
  have hd := (scalar 0).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ)
    (A.forward_derivative 0 b t (P t))
  change HasDerivWithinAt (fun r => scalar 0 ((A.transport 0).op b (A.flow.transport.clip r)
      (lower 0 1 (Nat.le_succ 0) (P t))))
    (scalar 0 ((A.transport 0).op b t (A.advection 0 t (P t)))) _ _ at hd
  simpa only [A.transport_scalar,scalar_lower,test] using hd

end SingleControl.HigherTorus
