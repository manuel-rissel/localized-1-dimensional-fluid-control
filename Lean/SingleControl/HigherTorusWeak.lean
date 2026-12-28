module
public import SingleControl.HigherTorusTest

/-! The periodic scalar equation tested in space and time. -/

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
variable {P : Time S → Space 1} {d : Time S → Scalar}
local notation "U" => A.flow.transport
local notation "N" => perturbation A.path

theorem transport_inner (s t : I) (x y : Scalar) :
    ⟪(U).op s t x,(U).op s t y⟫_ℝ = ⟪x,y⟫_ℝ :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (A.flow.Φ t s)
    (A.flow.area t s)).inner_map_map x y

theorem test_cont (hp : Tests A P d) : Continuous (test P) :=
  (scalar 1).continuous.comp hp.1

theorem material_cont (hp : Tests A P d) : Continuous (material A P d) :=
  by
  have he := A.advection_strong 0
  have hf : Continuous (fun t => (t,P t)) := continuous_id.prodMk hp.1
  have hh := he.comp hf
  exact hp.2.1.add ((scalar 0).continuous.comp hh)

theorem test_primitive (b : I) (hp : Tests A P d) :
    Primitive (frame U b (test P)) (frame U b (material A P d)) S := by
  intro s hs t ht
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (frame_cont U b (test_cont A hp)).continuousOn _
    ((frame_cont U b (material_cont A hp)).intervalIntegrable _ _)
  intro r hr
  have h : r ∈ Ioo 0 S := Ioo_subset_Ioo (le_min hs.1 ht.1) (max_le hs.2 ht.2) hr
  let a : I := ⟨r,Ioo_subset_Icc_self h⟩
  rw [frame,show (U).clip r = a from projIcc_of_mem (U).time a.property]
  exact ((test_derivative A hp b a).hasDerivAt (Icc_mem_nhds h.1 h.2)).hasDerivWithinAt

/-- Integrated weak equation, against all continuous H¹ tests with
continuous time derivative in L². The physical scalar is the first
component of the real Fourier representation. -/
def Weak (x : Scalar) (g : ℝ → Scalar) (s : I) (w : I → Scalar) : Prop :=
  Continuous w ∧ ∀ P d, Tests A P d → ∀ t : I,
    ⟪test P t,w t⟫_ℝ - ⟪test P s,x⟫_ℝ =
      (∫ r in (s:ℝ)..(t:ℝ), ⟪material A P d ((U).clip r),w ((U).clip r)⟫_ℝ) +
        ∫ r in (s:ℝ)..(t:ℝ), ⟪test P ((U).clip r),net U N g w r⟫_ℝ

theorem weak_of_mild (hg : IntegrableOn g (Icc 0 S)) (h : Mild U N x g s w) :
    Weak A x g s w := by
  refine ⟨h.1,fun P d hp t => ?_⟩
  have hi := parts s.property t.property (frame_cont U t (test_cont A hp))
    (frame_cont U t h.1) (frame_cont U t (material_cont A hp))
    (source_int U (net_int U N hg h.1) t) (test_primitive A t hp)
    (h.frame_primitive A.flow.laws hg t)
  simpa only [frame,source,Kernel.clip_eq,transport_inner,h.initial A.flow.laws] using hi

end SingleControl.HigherTorus
