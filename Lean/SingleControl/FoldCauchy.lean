module
public import SingleControl.FoldLap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuation of Cauchy data through the common component -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

variable {Q : Placement F} {f : Plane → ℝ}

theorem move_wall (Q : Placement F) (j : ι) (hf : ContDiff ℝ ∞ f)
    {s : ℝ} (hs : s ∈ Ioo F.a F.b) :
    wallD c (f ∘ (Q.S j).act) s = wallD c f (F.e j*s+F.d j) := by
  unfold wallD
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp _ ((Q.S j).derivative _)).fderiv,
    ContinuousLinearMap.comp_apply,map_neg,Q.normal j _ hs,Q.point j _ hs]

theorem normal_zero (F : Family dom p ι) (hf : ContDiff ℝ ∞ f)
    (hv : ∀ s ∈ Ioo F.a F.b, f (c.ξ s) = 0)
    (hn : ∀ s ∈ Ioo F.a F.b, wallD c f s = 0)
    {A : Set Plane} (ha : frontier Ω ∩ A ⊆ c.ξ '' Ioo F.a F.b) :
    ∀ y ∈ frontier Ω ∩ A, f y = 0 ∧ fderiv ℝ f y = 0 := by
  intro y hy
  obtain ⟨s,hs,rfl⟩ := ha hy
  refine ⟨hv _ hs,wall_derivative_zero (base_inside F) hf hv hs ?_⟩
  simpa only [wallD,map_neg,neg_eq_zero] using hn s hs

theorem Room.sub (r : Room Q) : r.D ⊆ Ω := by
  intro x hx
  simpa only [Q.base_act] using r.maps F.base hx

theorem lap_stream {f : Switched.Stream} (hu : f.Harmonic Ω) {y : Plane} (hy : y ∈ Ω) :
    coordinateLaplacian f.ψ y = 0 := by
  simp only [coordinateLaplacian,iteratedFDeriv_two_apply]
  exact hu y hy

theorem Room.propagate (r : Room Q) (j : ι) {u : Switched.Stream} {a : ℝ} (hu : u.Harmonic Ω)
    (hv : ∀ s ∈ Ioo F.a F.b, u.ψ (c.ξ (F.e j*s+F.d j)) = F.e j * u.ψ (c.ξ s) + a)
    (hn : ∀ s ∈ Ioo F.a F.b, wallD c u.ψ (F.e j*s+F.d j) = F.e j * wallD c u.ψ s) :
    ∀ x ∈ r.D, u.ψ ((Q.S j).act x) = F.e j * u.ψ x + a := by
  obtain ⟨A,hp,hw⟩ := r.patch
  let g := u.ψ ∘ (Q.S j).act
  let w := fun x => F.e j * u.ψ x + a
  have hg : ContDiff ℝ ∞ g := u.smooth.comp (Q.S j).smooth
  have hw' : ContDiff ℝ ∞ w := (contDiff_const.mul u.smooth).add contDiff_const
  have hv' (s) (hs : s ∈ Ioo F.a F.b) : (g-w) (c.ξ s) = 0 := by
    simp only [g,w,Pi.sub_apply,Function.comp_apply,Q.point j s hs,hv s hs,sub_self]
  have hn' (s) (hs : s ∈ Ioo F.a F.b) : wallD c (g-w) s = 0 := by
    have hd : HasFDerivAt w (F.e j • fderiv ℝ u.ψ (c.ξ s)) (c.ξ s) :=
      (((u.smooth.differentiable (by simp) _).hasFDerivAt).const_mul (F.e j)).add_const a
    change fderiv ℝ (g-w) (c.ξ s) _ = _
    rw [fderiv_sub (hg.differentiable (by simp) _) hd.differentiableAt,hd.fderiv,
      sub_apply,smul_apply,smul_eq_mul]
    change wallD c (u.ψ ∘ (Q.S j).act) s - F.e j * wallD c u.ψ s = 0
    rw [move_wall Q j u.smooth hs,hn _ hs,sub_self]
  have h0 := normal_zero F (hg.sub hw') hv' hn' hw
  have hd : WallData Ω r.D A (g-w) := by
    refine ⟨hg.sub hw',?_,fun y hy => (h0 y hy).1,fun y hy => (h0 y hy).2⟩
    intro x hx
    rw [lap_sub hg hw', (Q.S j).lap u.smooth, lap_scale u.smooth, lap_stream hu (r.maps j hx),
      lap_stream hu (r.sub hx),mul_zero,sub_self]
  exact fun _ hx => hd.equal dom r.openD r.conn r.sub hp hx

theorem Room.copies (r : Room Q) (j : ι) (q : Test F) :
    ∀ x ∈ r.D, q.U.ψ ((Q.S j).act x) = F.e j * q.U.ψ x := by
  simpa only [add_zero] using r.propagate j (a := 0) q.harmonic
    (fun s hs => by rw [q.value j s hs,q.base hs,add_zero]) (q.normal j)

end SingleControl.Fold

