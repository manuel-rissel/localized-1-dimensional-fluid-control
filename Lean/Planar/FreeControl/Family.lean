module

public import Planar.FreeControl.Convergence

/-! # Joint continuous dependence in the lifted boundary problem -/

@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {ν T Δ s b t d : ℝ} {F G : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μΩ" => volume.restrict Ω
variable {z y : ℝ → Scalar Ω} {W V A B : ℝ → H Ω} {f a : ℝ → ℝ}
  {z₀ y₀ : Scalar Ω} {M R K C : ℝ}
variable {L P : ℝ → Scalar Ω →L[ℝ] H Ω}
variable {ι : Type*} {l : Filter ι} {L' : ι → ℝ → Scalar Ω →L[ℝ] H Ω}
  {F' W' : ι → ℝ → H Ω} {z' : ι → ℝ → Scalar Ω} {z₀' : ι → Scalar Ω}
variable {Q : Type*} [TopologicalSpace Q] {q : Q} {p : ι → Q}

namespace Fields
variable {b : Q → Fields Ω} {e : Fields Ω} {e' : ι → Fields Ω}

/-- Arbitrary topological parameters for boundary controls. The
multipliers vary in operator norm. -/
structure Family (dom : Domain Ω Γ) (b : Q → Fields Ω) (T : ℝ) : Prop where
  valid : ∀ q, Valid dom (b q) T
  value : Continuous (fun x : Q × ℝ => (b x.1).g x.2)
  gradient : Continuous (fun x : Q × ℝ => (b x.1).grad x.2)
  time : Continuous (fun x : Q × ℝ => (b x.1).dt x.2)
  potential : Continuous (fun x : Q × ℝ => (b x.1).U x.2)
  drift : Continuous (fun x : Q × ℝ => (b x.1).D x.2)
  mult : Continuous (fun x : Q × ℝ => (b x.1).M x.2)

theorem Family.operator_continuous (h : Family dom b T) :
    Continuous (fun x : Q × ℝ => (b x.1).operator dom x.2) :=
  h.drift.add (h.mult.clm_comp continuous_const)

theorem Family.offset_continuous (h : Family dom b T) (ν : ℝ) :
    Continuous (fun x : Q × ℝ => (b x.1).offset ν x.2) :=
  ((h.drift.clm_apply h.value).sub (h.gradient.const_smul ν)).sub h.time

theorem Family.load_limit (h : Family dom b T) (hp : Tendsto p l (𝓝 q)) (ν : ℝ)
    (hf : MemLp F 2 τ) (hf' : ∀ i, MemLp (F' i) 2 τ) (hF : L2limit T l F' F) :
    L2limit T l (fun i => (b (p i)).load ν (F' i)) ((b q).load ν F) := by
  have h₀ := (h.valid q).shift ν
  have h₁ (i) := (h.valid (p i)).shift ν
  have ho := l2_uniform h₀ h₁
    (joint_limit (a := fun q => (b q).offset ν) (h.offset_continuous ν) hp)
  exact hF.turn.add ho ((turnField Ω).comp_memLp' hf)
    (fun i => (turnField Ω).comp_memLp' (hf' i))
    (continuous_mem h₀) (fun i => continuous_mem (h₁ i))

theorem tangent_uniform (dom : Domain Ω Γ) : UniformContinuous dom.tangent := by
  have h : UniformContinuous (@tangentJet Ω) :=
    (show Isometry (@tangentJet Ω) from fun _ _ => rfl).uniformContinuous
  exact h.comp (reconstruction dom.curl_bijective).toContinuousLinearMap.uniformContinuous

theorem Solves.velocity_continuous (h : Valid dom e T) (r : e.Solves dom ν T F z₀ z W) :
    ContinuousOn (e.velocity dom z) (Icc 0 T) :=
  h.potential.add ((tangent_uniform dom).continuous.comp_continuousOn r.continuous)

theorem Solves.tendsto (h : Family dom b T) (hp : Tendsto p l (𝓝 q))
    (hν : 0 < ν) (hT : 0 ≤ T) (hf : MemLp F 2 τ) (hf' : ∀ i, MemLp (F' i) 2 τ)
    (r : (b q).Solves dom ν T F z₀ z W)
    (r' : ∀ i, (b (p i)).Solves dom ν T (F' i) (z₀' i) (z' i) (W' i))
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
  obtain ⟨ha,hw⟩ := (r.reduced h₀).tendsto hν hT
    (fun i => (r' i).reduced (h₁ i)) h₀.op (fun i => (h₁ i).op)
    (h₀.load_mem ν hf) (fun i => (h₁ i).load_mem ν (hf' i)) (hz.sub hg₀) hop
    (h.load_limit hp ν hf hf' hF)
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
