module
public import SingleControl.VariableReduced
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Strong convergence of the physical vorticity flux -/
@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {κ μ ν T t : ℝ} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {z y : ℝ → Scalar Ω} {W V : ℝ → H Ω} {z₀ y₀ : Scalar Ω} {M K : ℝ}
  {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

variable {ι : Type*} {l : Filter ι} {L' : ι → ℝ → Scalar Ω →L[ℝ] H Ω}
  {F' W' : ι → ℝ → H Ω} {z' : ι → ℝ → Scalar Ω} {z₀' : ι → Scalar Ω} {ν' : ι → ℝ}
open SingleControl.EndpointRank

theorem L2limit.map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : L2limit T l F' F) (hf : MemLp F 2 τ) (hf' : ∀ i, MemLp (F' i) 2 τ)
    (A : H Ω →L[ℝ] E) :
    L2limit T l (fun i s => A (F' i s)) (fun s => A (F s)) := by
  have he (u : ℝ → H Ω) (hu : MemLp u 2 τ) :
      ⇑(A.compLpL 2 τ (hu.toLp u)) =ᵐ[τ] (fun t => A (u t)) :=
    (A.coeFn_compLpL _).trans (hu.coeFn_toLp.mono fun _ ht => congrArg A ht)
  exact (L2limit.iff_lp (he F hf) (fun i => he _ (hf' i))).mpr
    (((A.compLpL 2 τ).continuous.tendsto _).comp (h.toLp hf hf'))

namespace Fields
variable {Q : Type*} [TopologicalSpace Q] {q : Q} {p : ι → Q}
  {b : Q → Fields Ω} {e : Fields Ω}

def total (e : Fields Ω) (dom : Domain Ω Γ) (ν : ℝ) (F : ℝ → H Ω)
    (z : ℝ → Scalar Ω) (W : ℝ → H Ω) :=
  reducedFlux dom ν (e.operator dom) (e.load ν F) (z-e.g) (W-e.grad) + e.dt

theorem Solves.total_flux (r : e.Solves dom ν T F z₀ z W) (he : Valid dom e T) :
    MemLp (e.total dom ν F z W) 2 τ ∧ WeakFlux T z (e.total dom ν F z W) := by
  have h := (r.reduced he).path
  have ha := flux_add h.equation he.derivative h.flux (continuous_mem he.time)
  rw [sub_add_cancel] at ha
  exact ⟨h.flux.add (continuous_mem he.time),ha⟩

theorem Solves.vary_total (hv : Tendsto ν' l (𝓝 ν)) (h : Family dom b T) (hp : Tendsto p l (𝓝 q))
    (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ) (hf' : ∀ i, MemLp (F' i) 2 τ)
    (r : (b q).Solves dom ν T F z₀ z W)
    (r' : ∀ i, (b (p i)).Solves dom (ν' i) T (F' i) (z₀' i) (z' i) (W' i))
    (hz : Tendsto z₀' l (𝓝 z₀)) (hF : L2limit T l F' F) :
    L2limit T l (fun i => (b (p i)).total dom (ν' i) (F' i) (z' i) (W' i))
      ((b q).total dom ν F z W) := by
  have h₀ := h.valid q
  have h₁ (i) := h.valid (p i)
  obtain ⟨hc,hw,_⟩ := r.vary hv h hp hν hT.le hf hf' r' hz hF
  have hg := joint_limit (T := T) (a := fun q => (b q).g) h.value hp
  have hop := joint_limit (T := T) (a := fun q => (b q).operator dom) h.operator_continuous hp
  have hd := l2_uniform h₀.gradient (fun i => (h₁ i).gradient)
    (joint_limit (a := fun q => (b q).grad) h.gradient hp)
  have he := ((hw.toLp r.dissipation (fun i => (r' i).dissipation)).sub
    (hd.toLp (continuous_mem h₀.gradient) (fun i => continuous_mem (h₁ i).gradient)))
  have he' : L2limit T l (fun i => W' i - (b (p i)).grad) (W - (b q).grad) := by
    have hs (W G : ℝ → H Ω) (hW : MemLp W 2 τ) (hG : MemLp G 2 τ) :
        ⇑(hW.toLp W - hG.toLp G) =ᵐ[τ] W - G :=
      (Lp.coeFn_sub _ _).trans (hW.coeFn_toLp.sub hG.coeFn_toLp)
    exact (L2limit.iff_lp (hs _ _ r.dissipation (continuous_mem h₀.gradient))
      (fun i => hs _ _ (r' i).dissipation (continuous_mem (h₁ i).gradient))).mpr he
  have hu := (r.reduced h₀).flux_limit hT (fun i => (r' i).reduced (h₁ i)) h₀.op
    (fun i => (h₁ i).op) (h₀.load_mem ν hf) (fun i => (h₁ i).load_mem (ν' i) (hf' i))
    hv hop (h.vary_load hp hv hf hf' hF) he' (hc.sub hg)
  have ht := l2_uniform h₀.time (fun i => (h₁ i).time)
    (joint_limit (a := fun q => (b q).dt) h.time hp)
  exact hu.add ht (r.reduced h₀).path.flux (fun i => ((r' i).reduced (h₁ i)).path.flux)
    (continuous_mem h₀.time) (fun i => continuous_mem (h₁ i).time)

end Fields

end Planar.FreeControl

