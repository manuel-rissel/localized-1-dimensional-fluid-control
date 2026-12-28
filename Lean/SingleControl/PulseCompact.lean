module

public import SingleControl.PulseVariationCompact
public import Boundary.GalerkinCompact
public import Boundary.WeakModes
import Mathlib.Tactic.Positivity

/-!
# Compactness for the auxiliary velocities

Bounded variation of each fixed velocity coefficient suffices even
with jumps. The spatial Galerkin tail is controlled by the curl.
Injectivity of the graph embedding then gives weak convergence in
the graph space along the whole extracted subsequence.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

set_option maxHeartbeats 2200000

variable {Ω Γ : Set Plane} {T B M : ℝ} {μ : Measure ℝ}

theorem graph_injective (ho : IsOpen Ω) :
    Function.Injective ((val Ω).compLpL 2 μ) := by
  intro u v h
  apply Lp.ext
  have hu := (val Ω).coeFn_compLpL u
  rw [h] at hu
  filter_upwards [hu,(val Ω).coeFn_compLpL v] with t ht h'
  exact val_injective ho (ht.symm.trans h')

theorem graph_weak (dom : Domain Ω Γ) (u : ℕ → Lp (X Ω) 2 μ)
    (hb : ∀ n, ‖(curl Ω).compLpL 2 μ (u n)‖ ≤ M)
    (v : Lp (H Ω) 2 μ) (hv : Tendsto (fun n => (val Ω).compLpL 2 μ (u n)) atTop (𝓝 v)) :
    ∃ w : Lp (X Ω) 2 μ, (val Ω).compLpL 2 μ w = v ∧ ‖(curl Ω).compLpL 2 μ w‖ ≤ M ∧
      ∀ L : Lp (X Ω) 2 μ →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L w)) := by
  obtain ⟨w,_,_,hw,he,_⟩ := dom.weak_modes u hb v hv
  refine ⟨w,hw,he,?_⟩
  intro L
  by_contra hn
  obtain ⟨S,hS,hs⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  choose φ hφ hbad using frequently_atTop.mp hs
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨w',U,_,hw',_,hc⟩ :=
    dom.weak_modes (fun n => u (φ n)) (fun n => hb (φ n)) v (hv.comp ht)
  have heq : w' = w := graph_injective dom.isOpen (hw'.trans hw.symm)
  rw [heq] at hc
  obtain ⟨k,hk⟩ := ((hc L).eventually hS).exists
  exact hbad k hk

local notation "μT" => (volume.restrict (Icc 0 T))

theorem velocity_compact (dom : Domain Ω Γ) (m : DirichletModes Ω)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (u : ℕ → Lp (X Ω) 2 μT) (v : ℕ → ℝ → H Ω)
    (hb : ∀ n, ‖(curl Ω).compLpL 2 μT (u n)‖ ≤ M)
    (hu : ∀ n, ∀ᵐ t ∂μT, val Ω (u n t) = v n t)
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖v n t‖ ≤ B)
    (hv : ∀ i, ∃ V : ℝ, 0 ≤ V ∧ ∀ n,
      Variation T V (fun t => ⟪v n t,(m.velocity i).val⟫_ℝ)) :
    ∃ (φ : ℕ → ℕ) (w : Lp (X Ω) 2 μT), StrictMono φ ∧
      Tendsto (fun n => (val Ω).compLpL 2 μT (u (φ n))) atTop
        (𝓝 ((val Ω).compLpL 2 μT w)) ∧ ‖(curl Ω).compLpL 2 μT w‖ ≤ M ∧
      ∀ L : Lp (X Ω) 2 μT →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L w)) := by
  have hc (i : m.ι) :
      IsCompact (closure (range (fun n => m.timeCoefficient i (u n)))) := by
    obtain ⟨V,hV,hv'⟩ := hv i
    refine variation_compact hT (mul_nonneg hB (norm_nonneg (m.velocity i).val)) hV _
      (fun n t => ⟪v n t,(m.velocity i).val⟫_ℝ) ?_ ?_ hv'
    · intro n
      filter_upwards [(innerSL ℝ (m.velocity i).val).coeFn_compLpL
        ((val Ω).compLpL 2 μT (u n)),(val Ω).coeFn_compLpL (u n),hu n] with t h₁ h₂ h₃
      rw [DirichletModes.timeCoefficient,h₁,h₂,h₃,real_inner_comm]
      rfl
    · intro n t ht
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hs n t ht) (norm_nonneg _))
  refine (dom.galerkin_compact m u hb hc).elim fun φ hlim => ?_
  refine hlim.elim fun z hφz => ?_
  refine (graph_weak dom (fun n => u (φ n)) (fun n => hb (φ n)) z hφz.2).elim fun w hw => ?_
  refine ⟨φ,w,hφz.1,?_,hw.2⟩
  rw [hw.1]
  exact hφz.2

end SingleControl.Pulse.Cartesian
