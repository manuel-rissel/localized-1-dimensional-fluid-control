module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevFourierTail

@[expose] public section

/-! The concrete finite boxes exhaust the entire integral frequency lattice. -/

noncomputable section

namespace FlowAnalysis.SobolevFourierTail

open Filter FourierLeray TorusFourier TorusSobolev RealSobolevDensity
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

theorem box_tendsto : Tendsto box atTop atTop := by
  classical
  apply tendsto_atTop_atTop.mpr
  intro S
  let radius (k : Frequency) : ℕ := Finset.univ.sup (fun j : Fin 2 => (k j).natAbs)
  refine ⟨S.sup radius, fun M hM k hk => ?_⟩
  rw [mem_box]
  intro j
  have hN : (k j).natAbs ≤ M :=
    (Finset.le_sup (f := fun j : Fin 2 => (k j).natAbs) (Finset.mem_univ j)).trans
      ((Finset.le_sup (f := radius) hk).trans hM)
  have hZ : |k j| ≤ (M : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hN
  obtain ⟨hlo, hhi⟩ := abs_le.mp hZ
  constructor <;> omega

theorem symmetric_box_tendsto :
    Tendsto (fun N => symmetricSet (box N)) atTop atTop :=
  symmetricSet_tendsto.comp box_tendsto

/-- No derivative beyond the stated Sobolev order is needed for convergence
of one fixed datum along the chosen concrete sequence of boxes. -/
theorem truncate_box_tendsto (s : ℝ) (u : Sobolev s) :
    Tendsto (fun N => truncate s (symmetricSet (box N)) u.val) atTop (𝓝 u) :=
  (truncate_tendsto s u).comp symmetric_box_tendsto

theorem smoothApproximation_box_tendsto (m : ℕ) (u : Sobolev (m : ℝ))
    (hu : TorusReal.IsReal u.val) :
    Tendsto (fun N => RealSmoothSobolev.realize m (smoothApproximation (box N) u.val))
      atTop (𝓝 u) :=
  (smoothApproximation_tendsto m u hu).comp box_tendsto

end FlowAnalysis.SobolevFourierTail
