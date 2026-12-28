module
public import SingleControl.HigherTorusWeak

/-! Backward testing for uniqueness among continuous L² solutions. -/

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
local notation "U" => A.flow.transport
local notation "N" => perturbation A.path

def carrier (v : Space 1) (t r : I) := (A.transport 1).op r t v
def rate (v : Space 1) (t r : I) := -scalar 0 (A.advection 0 r (carrier A v t r))

private theorem trajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Kernel S E) (t : I) (v : E) : Continuous (fun r => K.op r t v) :=
  K.strong.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)

theorem rate_cont (v : Space 1) (t : I) : Continuous (rate A v t) := by
  have hc : Continuous (carrier A v t) := trajectory (A.transport 1) t v
  have he := A.advection_strong 0
  have hf : Continuous (fun r => (r,carrier A v t r)) := continuous_id.prodMk hc
  have hh := he.comp hf
  exact ((scalar 0).continuous.comp hh).neg

theorem carrier_derivative (v : Space 1) (t r : I) :
    HasDerivWithinAt (fun a => scalar 1 (carrier A v t ((U).clip a))) (rate A v t r)
      (Icc 0 S) r := by
  have hd := (scalar 0).hasFDerivAt.comp_hasDerivWithinAt (r:ℝ) (A.transport_derivative 0 v t r)
  have hn (q : Space 0) : scalar 0 (-q) = -scalar 0 q := (scalar 0).toLinearMap.map_neg _
  simp only [Function.comp_def,A.transport_scalar,scalar_lower,hn] at hd
  simp only [carrier,rate,A.transport_scalar]
  exact hd

theorem carrier_cont (v : Space 1) (t : I) : Continuous (carrier A v t) :=
  trajectory (A.transport 1) t v

theorem transported (v : Space 1) (t : I) : Tests A (carrier A v t) (rate A v t) :=
  ⟨carrier_cont A v t,rate_cont A v t,carrier_derivative A v t⟩

theorem carrier_source (v : Space 1) (t r : I) :
    material A (carrier A v t) (rate A v t) r = 0 := neg_add_cancel _

theorem carrier_pairing (v : Space 1) (t r : I) (z : Scalar) :
    ⟪scalar 1 v,(U).op t r z⟫_ℝ = ⟪test (carrier A v t) r,z⟫_ℝ := by
  rw [test,carrier,A.transport_scalar,← transport_inner A t r _ z,A.flow.laws.comp,A.flow.laws.diag]

theorem weak_pairing (hg : IntegrableOn g (Icc 0 S)) (h : Weak A x g s w)
    (v : Space 1) (t : I) :
    ⟪scalar 1 v,w t⟫_ℝ = ⟪scalar 1 v,(U).op t s x +
      (∫ r in (s:ℝ)..(t:ℝ), source U (net U N g w) t r)⟫_ℝ := by
  have he := h.2 _ _ (transported A v t) t
  have h₀ : test (carrier A v t) t = scalar 1 v := congrArg (scalar 1) ((A.transport_laws 1).diag t v)
  simp only [carrier_source,inner_zero_left,intervalIntegral.integral_zero,zero_add,h₀] at he
  rw [inner_add_right,carrier_pairing,← inner_right
    (between_int (source_int U (net_int U N hg h.1) t) s t)]
  simp only [source,carrier_pairing]
  exact sub_eq_iff_eq_add'.mp he

theorem weak_iff (hg : IntegrableOn g (Icc 0 S)) :
    Weak A x g s w ↔ Mild U N x g s w := by
  refine ⟨?_,weak_of_mild A hg⟩
  intro h
  apply (mild_iff hg h.1).mpr
  intro t
  let y := (U).op t s x +
    (∫ r in (s:ℝ)..(t:ℝ), source U (net U N g w) t r)
  have he : (fun z : Scalar => ⟪z,w t⟫_ℝ) = (fun z : Scalar => ⟪z,y⟫_ℝ) := by
    apply scalar_dense.equalizer (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
    funext v
    exact weak_pairing A hg h v t
  exact ext_inner_left ℝ fun z => congrFun he z

end SingleControl.HigherTorus
