module
public import SingleControl.IdealEndpointTests
public import SingleControl.InjectDependContinuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuity and uniqueness of the vorticity after the injection -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {L : E →ₗ[ℝ] Scalar Ω} {dom : Domain Ω Γ}


variable {u : Plan dom ψ P W L a η ε} {p : Data Ω T} {y : E} {z w : ℝ → Scalar Ω}

def Plan.force (u : Plan dom ψ P W L a η ε) (p : Data Ω T) (t : ℝ) :=
  p.2 (u.b-u.r^2+t)

theorem Plan.force_mem (u : Plan dom ψ P W L a η ε) (p : Data Ω T) :
    MemLp (u.force p) 2 (volume.restrict (Icc 0 (u.r^2))) := by
  have hf := Planar.Interior.Passage.shift_force
    (u.aux.pre.start.trans u.aux.pre.interval).le (sub_le_self _ (sq_nonneg _))
    u.aux.stop (Lp.memLp p.2)
  rw [sub_sub_cancel] at hf
  exact hf

theorem Plan.force_cost (u : Plan dom ψ P W L a η ε) (p q : Data Ω T) :
    work (u.r^2) (u.force p - u.force q) ≤ ‖p.2-q.2‖^2 := by
  change (∫ t in Icc (0:ℝ) (u.r^2), ‖(⇑p.2-⇑q.2) (u.b-u.r^2+t)‖^2) ≤ _
  rw [integral_Icc_eq_integral_Ioo,← Reset.cost,cost_shift _ _ (sq_nonneg _),
    add_zero,sub_add_cancel]
  exact (cost_mono (Ioo_subset_Ioo (u.aux.pre.start.trans u.aux.pre.interval).le
    u.aux.stop) ((Lp.memLp p.2).sub (Lp.memLp q.2))).trans_eq (force_difference _ _)

theorem Plan.wall_unique (u : Plan dom ψ P W L a η ε) (hψ : ContDiff ℝ ∞ ψ)
    (hz : u.wall p y x z) (hw : u.wall p y x w) : z (u.r^2) = w (u.r^2) := by
  obtain ⟨G,hG⟩ := hz
  obtain ⟨V,hV⟩ := hw
  exact hV.end_unique hG hψ (u.aux.smooth y).continuous.continuousOn
    (pow_pos u.aux.radius 2) (u.force_mem p)

theorem Plan.wall_continuous (u : Plan dom ψ P W L a η ε) (hψ : ContDiff ℝ ∞ ψ)
    {I : Type*} [TopologicalSpace I] {p : I → Data Ω T} {y : I → E} {x : I → Scalar Ω}
    {z : I → ℝ → Scalar Ω} (hp : Continuous p) (hy : Continuous y) (hx : Continuous x)
    (h : ∀ i, u.wall (p i) (y i) (x i) (z i)) :
    Continuous fun i => z i (u.r^2) := by
  obtain ⟨C,_,hc,hs⟩ := u.aux.support
  refine Injection.wall_continuous (dom := dom) (α := fun i => u.aux.α (y i))
    (f := fun i => u.force (p i)) hψ (pow_pos u.aux.radius 2)
    (fun i => u.aux.smooth _) (fun i => (hs _).trans hc)
    (fun k => (u.aux.joint k).comp ((hy.comp continuous_fst).prodMk continuous_snd))
    hx (fun i => u.force_mem _) ?_ h
  intro i
  have ht : Tendsto (fun j => ‖(p j).2-(p i).2‖^2) (𝓝 i) (𝓝 0) := by
    simpa using ((hp.snd.tendsto i).sub_const (p i).2).norm.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => work_nonneg _ _) (fun _ => u.force_cost _ _)

theorem Plan.update_continuous (u : Plan dom ψ P W L a η ε) :
    Continuous u.update := (recover dom).continuous.comp (Grid.pull u.aux.area).continuous

end SingleControl.Injection
