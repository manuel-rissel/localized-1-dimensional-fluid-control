module
public import SingleControl.HigherEulerBalance
public import Planar.Linearised.WallCarrier
public import SingleControl.EnergyPath

/-! Test functions in Eulerian and material coordinates. -/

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


def test (P : Motion Ω) (r : Time S) : Scalar Ω := (P.q r).1

def material (Y P : Motion Ω) (r : Time S) : Scalar Ω :=
  P.r r + (P.q r).2.2.1 (Y.q r).1

theorem test_cont (P : Motion Ω) : Continuous (test (S := S) P) :=
  (P.cont.comp continuous_subtype_val).fst

theorem material_cont (Y P : Motion Ω) : Continuous (material (S := S) Y P) :=
  (P.slope.comp continuous_subtype_val).add
    ((P.cont.comp continuous_subtype_val).snd.snd.fst.clm_apply
      ((Y.cont.comp continuous_subtype_val).fst))

theorem transport_inner (s t : I) (x y : Scalar Ω) :
    ⟪A.flow.transport.op s t x,A.flow.transport.op s t y⟫_ℝ = ⟪x,y⟫_ℝ :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (A.flow.Φ t s)
    (A.flow.area t s)).inner_map_map x y

include hv hy in
theorem test_primitive (b : I) (hp : ∀ r ∈ Icc 0 S, P.q r ∈ valid dom) :
    Primitive (frame A.flow.transport b (test P)) (frame A.flow.transport b (material Y P)) S := by
  intro s hs t ht
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (frame_cont A.flow.transport b (test_cont P)).continuousOn _
    ((frame_cont A.flow.transport b (material_cont Y P)).intervalIntegrable _ _)
  intro r hr
  have h : r ∈ Ioo 0 S := Ioo_subset_Ioo (le_min hs.1 ht.1) (max_le hs.2 ht.2) hr
  let a : I := ⟨r,Ioo_subset_Icc_self h⟩
  have he := A.carrier_derivative hv hy P b a (hp r a.property)
  have hd : HasDerivAt (frame A.flow.transport b (test P)) (frame A.flow.transport b (material Y P) r) r := by
    rw [frame,show A.flow.transport.clip r = a from projIcc_of_mem A.flow.transport.time a.property]
    refine (he.hasDerivAt (Icc_mem_nhds h.1 h.2)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds h.1 h.2] with u hu
    unfold frame test
    rw [show (A.flow.transport.clip u : ℝ) = u from congrArg Subtype.val (projIcc_of_mem A.flow.transport.time hu)]
  exact hd.hasDerivWithinAt

def Weak (Y : Motion Ω) (x : Scalar Ω) (g : ℝ → Scalar Ω)
    (s : I) (w : I → Scalar Ω) : Prop :=
  Continuous w ∧ ∀ P : Motion Ω, (∀ r ∈ Icc 0 S, P.q r ∈ valid dom) → ∀ t : I,
    ⟪test P t,w t⟫_ℝ - ⟪test P s,x⟫_ℝ =
      (∫ r in (s:ℝ)..(t:ℝ), ⟪material Y P (A.flow.transport.clip r),w (A.flow.transport.clip r)⟫_ℝ) +
        ∫ r in (s:ℝ)..(t:ℝ), ⟪test P (A.flow.transport.clip r),net A.flow.transport A.N g w r⟫_ℝ

include hv hy in
theorem weak_of_mild (hg : IntegrableOn g (Icc 0 S)) (h : Mild A.flow.transport A.N x g s w) :
    Weak A Y x g s w := by
  refine ⟨h.1,fun P hp t => ?_⟩
  have hi := parts s.property t.property (frame_cont A.flow.transport t (test_cont P))
    (frame_cont A.flow.transport t h.1) (frame_cont A.flow.transport t (material_cont Y P))
    (source_int A.flow.transport (net_int A.flow.transport A.N hg h.1) t) (test_primitive A hv hy t hp)
    (h.frame_primitive A.flow.laws hg t)
  simpa only [frame,source,Kernel.clip_eq,transport_inner,h.initial A.flow.laws] using hi

end SingleControl.HigherEuler
