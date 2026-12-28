module
public import SingleControl.LastCutSignal
public import Boundary.WallBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rescaled vorticity is exactly the Dirichlet bulk solution -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}
local notation "μ" => volume.restrict Ω


variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {D : Drift Ω} {z v : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B C : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) 1)

/-- A control interval in the original time variable. -/
abbrev Segment (l : TraceLifts w) (ν L b δ : ℝ) (F : ℝ → H Ω) (x : X Ω) :=
  ScalarSegment l ν (b-δ*1) b F x (signal L b δ) 0

def Multiplier (s : Segment l ν L b δ F x) (D : Drift Ω) :=
  ∀ᵐ t ∂τ, ∀ f : Scalar Ω, ∀ᵐ y ∂μ,
    D t f y = f y • ((δ • (l.motion (signal L b δ) 0 s.z (fastTime b 1 δ t)).val 0 : H Ω) y)

theorem bulk_eq (s : Segment l ν L b δ F x) (hg : s.graphBound)
    (hν : 0 < ν) (hδ : 0 < δ) (hb : 0 ≤ b-δ*1) (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hd : Multiplier s D) (hz : WeakDirichlet ν b 1 δ F D z G) (hi : z 0 = curl Ω x)
    (t : ℝ) (ht : t ∈ Icc 0 1) : s.z (fastTime b 1 δ t) = z t := by
  obtain ⟨W,p⟩ := s.remove_bulk hg (signal_smooth _ _ _).continuous continuous_zero zero_lt_one hδ
    hf hd hz hb
  simp only [Pi.zero_apply,zero_smul,add_zero,zero_mul] at p
  let Y := (fun r => s.z (fastTime b 1 δ r)) - z
  have h₀ : Y 0 = 0 := by simp only [Y,Pi.sub_apply,fastTime,mul_zero,add_zero,hi,s.initial,sub_self]
  have h₁ : ∀ᵐ y ∂μ, Y 0 y = 0 := by
    rw [h₀]
    exact Lp.coeFn_zero ℝ 2 μ
  exact sub_eq_zero.mp (p.zero w.mean.dom (mul_pos hδ hν).le h₁
    (Eventually.of_forall fun _ _ _ => rfl) ht)

theorem bulk_near (s : Segment l ν L b δ F x) (hg : s.graphBound)
    (hν : 0 < ν) (hδ : 0 < δ) (hb : 0 ≤ b-δ*1) (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hd : Multiplier s D) (hz : WeakDirichlet ν b 1 δ F D z G) (hi : z 0 = curl Ω x)
    {m : ℝ → ℝ} (hm : CurlBound w.mean.dom 1 z m) :
    NearDrift D (speed (-(Pulse.firstFlow w).Z) L) (fun t => δ*(1+m t)) 1 1 := by
  refine ⟨((memLp_const (1:ℝ)).add hm.1).const_mul δ,?_⟩
  filter_upwards [hd,hm.2,ae_restrict_mem measurableSet_Icc] with t h h' ht
  have he := bulk_eq s hg hν hδ hb hf hd hz hi t ht
  have hm' := h'.1
  refine ⟨by positivity,_,h,?_⟩
  filter_upwards [signal_split l L b hδ s.z t,h'.2] with y hy hv
  rw [hy,he,norm_smul,Real.norm_of_nonneg hδ.le,one_mul]
  exact mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_left zero_le_one)) hδ.le

end SingleControl.Cut
