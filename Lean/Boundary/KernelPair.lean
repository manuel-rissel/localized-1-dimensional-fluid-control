module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.InverseChart
public import Boundary.Conjugate
public import Mathlib.Analysis.Complex.Conformal

/-!
# The explicit potential and stream function in physical coordinates

The sign convention for the stream function makes H − iψ holomorphic.
We first pull back the two derivatives and then use holomorphy to obtain
smoothness of both integrals throughout the fluid.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.WallExtension
open Spatial HalfPlane Set Filter
open scoped Topology
variable {Ω Γ : Set Plane} {d : DiscMap Ω} {c : Chart Ω Γ} (a : WallExtension d c)

def head := logPotential a.s ∘ a.inverse
def stream := angleStream a.s ∘ a.inverse

theorem pair (ho : IsOpen Ω) {x : Plane} (hx : x ∈ Ω) :
    DifferentiableAt ℝ a.head x ∧ DifferentiableAt ℝ a.stream x ∧
    fderiv ℝ a.head x (1,0) = -fderiv ℝ a.stream x (0,1) ∧
    fderiv ℝ a.head x (0,1) = fderiv ℝ a.stream x (1,0) := by
  obtain ⟨hb,hb'⟩ := a.inverse_conformal ho hx
  obtain ⟨hH,hψ,h₁,h₂⟩ := conjugate a.labels (a.inverse_mem hx)
  have hv (v : Plane) : fderiv ℝ (logPotential a.s) (a.inverse x) v =
      fderiv ℝ (angleStream a.s) (a.inverse x) (-Transit.turn v) := by
    rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates _ v,
      FlowAnalysis.PhysicalStress.clm_apply_coordinates _ (-Transit.turn v),h₁,h₂]
    simp [Transit.turn]
    ring
  refine ⟨hH.comp x hb,hψ.comp x hb,?_⟩
  unfold head stream
  rw [fderiv_comp x hH hb,fderiv_comp x hψ hb]
  simp only [ContinuousLinearMap.comp_apply]
  constructor
  · rw [hv,← commute_turn _ hb']
    rw [show -Transit.turn ((1,0) : Plane) = -((0,1) : Plane) by simp [Transit.turn],map_neg,map_neg]
  · rw [hv,← commute_turn _ hb']
    simp [Transit.turn]

def analyticPair (z : ℂ) : ℂ := plane.symm (a.head (plane z), -a.stream (plane z))

theorem holomorphic (ho : IsOpen Ω) : DifferentiableOn ℂ a.analyticPair (plane ⁻¹' Ω) := by
  intro z hz
  obtain ⟨hH,hψ,h₁,h₂⟩ := a.pair ho (show plane z ∈ Ω from hz)
  have ha := plane.symm.hasFDerivAt.comp z
    ((hH.hasFDerivAt.prodMk hψ.hasFDerivAt.neg).comp z plane.hasFDerivAt)
  refine DifferentiableAt.differentiableWithinAt ?_
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨ha.differentiableAt,?_⟩
  have hd : fderiv ℝ a.analyticPair z = _ := ha.fderiv
  rw [hd]
  apply plane.injective
  ext <;> simp [plane]
  · exact h₂
  · exact h₁.symm

theorem interior {n : WithTop ℕ∞} (ho : IsOpen Ω) :
    ContDiffOn ℝ n a.head Ω ∧ ContDiffOn ℝ n a.stream Ω := by
  have h (x : Plane) (hx : x ∈ Ω) :
      ContDiffAt ℝ n (plane ∘ a.analyticPair ∘ plane.symm) x := by
    have hm : plane.symm x ∈ plane ⁻¹' Ω := by simpa using hx
    have hd := (a.holomorphic ho).analyticOnNhd (ho.preimage plane.continuous) _ hm
    exact plane.contDiff.contDiffAt.comp x
      ((hd.contDiffAt.restrict_scalars ℝ).comp x plane.symm.contDiff.contDiffAt)
  have he : plane ∘ a.analyticPair ∘ plane.symm = fun x => (a.head x,-a.stream x) := by
    ext <;> simp [analyticPair]
  rw [he] at h
  exact ⟨fun x hx => (h x hx).fst.contDiffWithinAt,fun x hx => by
    simpa using (h x hx).snd.neg.contDiffWithinAt (s := Ω)⟩

theorem formula_of_eq {H : Plane → ℝ} (he : EqOn H a.head Ω) : a.Formula H := by
  refine ⟨0,fun x y hy => ?_⟩
  have hm : (x,y) ∈ upper := hy
  rw [he (a.bij.mapsTo hm),head,Function.comp_apply,a.leftInverse hm,logPotential]
  simp only [zero_add]
  field_simp

end LocalizedBoundary.WallExtension
