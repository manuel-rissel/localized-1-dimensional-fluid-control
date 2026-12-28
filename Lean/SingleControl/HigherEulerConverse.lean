module
public import SingleControl.HigherEulerCarrier

/-! Transporting the terminal test backwards proves uniqueness of
distributional solutions without derivatives of the incoming scalar. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Set Filter MeasureTheory Planar.Linearised Planar.Linearised.Wall
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped Topology Interval ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S
open Planar.Interior Planar.Interior.Passage
variable {Y P : Motion Ω} {s t b : Time S} {x : Scalar Ω}
  {g : ℝ → Scalar Ω} {w : Time S → Scalar Ω}
  (hy : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t))


theorem travelled_source (hP : Travels dom Y S P) (r : I) : material Y P r = 0 := by
  rw [material,(hP r r.property).2,neg_add_cancel]

include hv hy in
theorem travelled_test (hP : Travels dom Y S P) (s t : I) :
    A.flow.transport.op t s (test P s) = test P t := by
  have he := test_primitive A hv hy t (fun r hr => (hP r hr).1)
    t t.property s s.property
  simp only [frame,travelled_source hP,map_zero,intervalIntegral.integral_zero,Kernel.clip_eq,
    A.flow.laws.diag] at he
  exact sub_eq_zero.mp he.symm

include hv hy in
theorem weak_pairing (hg : IntegrableOn g (Icc 0 S)) (h : Weak A Y x g s w)
    (hP : Travels dom Y S P) (t : I) :
    ⟪test P t,w t⟫_ℝ = ⟪test P t,A.flow.transport.op t s x +
      (∫ r in (s:ℝ)..(t:ℝ), source A.flow.transport (net A.flow.transport A.N g w) t r)⟫_ℝ := by
  have he := h.2 P (fun r hr => (hP r hr).1) t
  simp only [travelled_source hP,inner_zero_left,intervalIntegral.integral_zero,zero_add] at he
  have hp (r : I) (v : Scalar Ω) :
      ⟪test P t,A.flow.transport.op t r v⟫_ℝ = ⟪test P r,v⟫_ℝ := by
    rw [← travelled_test A hv hy hP r t,transport_inner]
  rw [inner_add_right,hp,← inner_right
    (between_int (source_int A.flow.transport (net_int A.flow.transport A.N hg h.1) t) s t)]
  simp only [source,hp]
  exact sub_eq_iff_eq_add'.mp he

include hv hy in
theorem mild_of_weak (hr : Rich dom Y S) (hg : IntegrableOn g (Icc 0 S))
    (h : Weak A Y x g s w) : Mild A.flow.transport A.N x g s w := by
  apply (mild_iff hg h.1).mpr
  intro t
  let y := A.flow.transport.op t s x +
    (∫ r in (s:ℝ)..(t:ℝ), source A.flow.transport (net A.flow.transport A.N g w) t r)
  have he : (fun z : Scalar Ω => ⟪z,w t⟫_ℝ) = (fun z : Scalar Ω => ⟪z,y⟫_ℝ) := by
    apply (hr t t.property).equalizer (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
    funext p
    exact weak_pairing A hv hy hg h p.property t
  exact ext_inner_left ℝ fun z => congrFun he z

include hv hy in
theorem weak_iff (hr : Rich dom Y S) (hg : IntegrableOn g (Icc 0 S)) :
    Weak A Y x g s w ↔ Mild A.flow.transport A.N x g s w :=
  ⟨mild_of_weak A hv hy hr hg,weak_of_mild A hv hy hg⟩

end SingleControl.HigherEuler
