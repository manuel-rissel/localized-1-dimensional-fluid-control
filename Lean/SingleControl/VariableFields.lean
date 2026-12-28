module
public import SingleControl.VariableLimits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Simultaneous changes of the lift, viscosity, initial curl and force -/
@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {κ μ ν T t : ℝ} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {z y : ℝ → Scalar Ω} {W V : ℝ → H Ω} {z₀ y₀ : Scalar Ω} {M K : ℝ}
  {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

variable {ι : Type*} {l : Filter ι} {L' : ι → ℝ → Scalar Ω →L[ℝ] H Ω}
  {F' W' : ι → ℝ → H Ω} {z' : ι → ℝ → Scalar Ω} {z₀' : ι → Scalar Ω}
variable {Q : Type*} [TopologicalSpace Q] {q : Q} {p : ι → Q}

namespace Fields
variable {b : Q → Fields Ω} {e : Fields Ω} {e' : ι → Fields Ω}

variable {ν' : ι → ℝ}

theorem Family.offset_joint (h : Family dom b T) :
    Continuous (fun z : (Q × ℝ) × ℝ => (b z.1.1).offset z.1.2 z.2) := by
  let u := fun z : (Q × ℝ) × ℝ => (z.1.1,z.2)
  have hu : Continuous u := (continuous_fst.fst.prodMk continuous_snd)
  exact (((h.drift.comp hu).clm_apply (h.value.comp hu)).sub
    (continuous_fst.snd.smul (h.gradient.comp hu))).sub (h.time.comp hu)

private theorem paired {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E]
    {g : A → ℝ → ℝ → E} {a : A} {a' : ι → A}
    (hc : Continuous (fun z : (A × ℝ) × ℝ => g z.1.1 z.1.2 z.2))
    (h : Tendsto a' l (𝓝 a)) (hv : Tendsto ν' l (𝓝 ν)) :
    L2limit T l (fun i => g (a' i) (ν' i)) (g a ν) := by
  have h₀ (x : A) (r : ℝ) : ContinuousOn (g x r) (Icc 0 T) :=
    (hc.comp (continuous_const (y := (x,r)) |>.prodMk continuous_id)).continuousOn
  exact l2_uniform (h₀ a ν) (fun i => h₀ (a' i) (ν' i))
    (joint_limit (a := fun x : A × ℝ => g x.1 x.2) hc (h.prodMk_nhds hv))

theorem Family.offset_limit (h : Family dom b T) (hp : Tendsto p l (𝓝 q))
    (hv : Tendsto ν' l (𝓝 ν)) :
    L2limit T l (fun i => (b (p i)).offset (ν' i)) ((b q).offset ν) :=
  paired (g := fun q => (b q).offset) h.offset_joint hp hv

theorem load_eq (e : Fields Ω) (ν : ℝ) (F : ℝ → H Ω) :
    e.load ν F = (fun t => turnField Ω (F t)) + e.offset ν := rfl

theorem Family.vary_load (h : Family dom b T) (hp : Tendsto p l (𝓝 q))
    (hv : Tendsto ν' l (𝓝 ν)) (hf : MemLp F 2 τ) (hf' : ∀ i, MemLp (F' i) 2 τ)
    (hF : L2limit T l F' F) :
    L2limit T l (fun i => (b (p i)).load (ν' i) (F' i)) ((b q).load ν F) := by
  have h₀ := (h.valid q).shift ν
  have h₁ (i) := (h.valid (p i)).shift (ν' i)
  simp only [load_eq]
  exact hF.turn.add (h.offset_limit hp hv) ((turnField Ω).comp_memLp' hf)
    (fun i => (turnField Ω).comp_memLp' (hf' i))
    (continuous_mem h₀) (fun i => continuous_mem (h₁ i))

theorem Solves.vary (hv : Tendsto ν' l (𝓝 ν)) (h : Family dom b T) (hp : Tendsto p l (𝓝 q))
    (hν : 0 < ν) (hT : 0 ≤ T) (hf : MemLp F 2 τ) (hf' : ∀ i, MemLp (F' i) 2 τ)
    (r : (b q).Solves dom ν T F z₀ z W)
    (r' : ∀ i, (b (p i)).Solves dom (ν' i) T (F' i) (z₀' i) (z' i) (W' i))
    (hz : Tendsto z₀' l (𝓝 z₀)) (hF : L2limit T l F' F) :
    TendstoUniformlyOn z' z l (Icc 0 T) ∧ L2limit T l W' W ∧
      TendstoUniformlyOn (fun i => (b (p i)).velocity dom (z' i))
        ((b q).velocity dom z) l (Icc 0 T) := by
  have h₀ := h.valid q
  have h₁ (i) := h.valid (p i)
  have hg : TendstoUniformlyOn (fun i => (b (p i)).g) (b q).g l (Icc 0 T) :=
    joint_limit (a := fun q => (b q).g) h.value hp
  have hg₀ := hg.tendsto_at (show 0 ∈ Icc (0:ℝ) T from ⟨le_rfl,hT⟩)
  have hop := joint_limit (T := T) (a := fun q => (b q).operator dom) h.operator_continuous hp
  obtain ⟨ha,hw⟩ := (r.reduced h₀).vary hv hν hT
    (fun i => (r' i).reduced (h₁ i)) h₀.op (fun i => (h₁ i).op)
    (h₀.load_mem ν hf) (fun i => (h₁ i).load_mem (ν' i) (hf' i)) (hz.sub hg₀) hop
    (h.vary_load hp hv hf hf' hF)
  have hv : TendstoUniformlyOn z' z l (Icc 0 T) := by
    have he := ha.add hg
    change TendstoUniformlyOn ((z'-(fun i => (b (p i)).g)) + _) _ _ _ at he
    rwa [sub_add_cancel,sub_add_cancel] at he
  refine ⟨hv,?_,?_⟩
  · have hd := l2_uniform h₀.gradient (fun i => (h₁ i).gradient)
      (joint_limit (a := fun q => (b q).grad) h.gradient hp)
    have he := L2limit.add hw hd (r.reduced h₀).path.dissipation
      (fun i => ((r' i).reduced (h₁ i)).path.dissipation)
      (continuous_mem h₀.gradient) (fun i => continuous_mem (h₁ i).gradient)
    simpa only [sub_add_cancel] using he
  · exact (joint_limit (a := fun q => (b q).U) h.potential hp).add
      ((tangent_uniform dom).comp_tendstoUniformlyOn hv)
end Fields

end Planar.FreeControl

