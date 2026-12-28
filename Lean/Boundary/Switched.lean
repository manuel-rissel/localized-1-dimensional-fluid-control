module

public import Boundary.SwitchedIteration
public import Boundary.SwitchedCell

/-!
# The affine endpoint map of the transport equation

One set of characteristic maps works for all times of entry, initial
data, parameters and tests. The initial scalar can be any L² class.
Each stage acts on the vorticity by a pullback on two disjoint images.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter MeasureTheory Spatial Characteristics Switched

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {flow : SteadyFlow c}
  {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E →ᵃ[ℝ] (Plane → ℝ)}

/-- The geometry and smooth backward extensions are independent of the
initial scalar and of the prescribed incoming programme. -/
structure SwitchedData (flow : SteadyFlow c) (S : ℝ) where
  X : Plane → Plane
  Y : Plane → Plane
  average : ∀ z ∈ Ω, flow.Z z = X z - (1/4:ℝ) • Y z
  stage : ℕ → Stage Ω
  tests : ∀ φ : TestSpace Ω, ∃ (A L m : ℝ) (u : Test c X Y A L m S),
    Pullback flow φ u ∧ ∀ n : ℕ, 0 < n → Nonempty (Fits u (stage n) (S/n))

namespace SwitchedData

variable (d : SwitchedData flow S) (hd : Coordinates flow S) (w₀ : Vorticity Ω)
  (ha : ∀ q : E, Continuous (a q) ∧ tsupport (a q) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))

def terminal : ℕ → E →ᵃ[ℝ] Vorticity Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt
      hd.compact.measure_lt_top).ne
  exact fun n => (d.stage n).family hd.opened.measurableSet w₀ ha c (S/n) n

theorem cells : CellData flow S a (d.terminal hd w₀ ha) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt
      hd.compact.measure_lt_top).ne
  have hΩ := hd.opened.measurableSet
  refine ⟨d.X,d.Y,w₀,d.average,?_⟩
  intro q
  obtain ⟨M,hm,hb⟩ := value_bound c (ha q).1 (ha q).2
  refine ⟨fun n j => (d.stage n).state hΩ w₀ ha c (S/n) j q,M,?_,?_⟩
  · intro n _
    refine ⟨(d.stage n).state_start _ _ _ _ _ _, rfl,?_⟩
    intro j _
    exact ((d.stage n).history hΩ w₀ (ha q).1 hm hb (S/n) j).balance hΩ
      ((d.stage n).state_ae hΩ w₀ ha c _ _ q)
  intro φ
  obtain ⟨A,L,m,u,hp,hu⟩ := d.tests φ
  refine ⟨A,L,m,u,hp,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro j _
  obtain ⟨fit⟩ := hu n hn
  have hstep := (d.stage n).state_ae hΩ w₀ ha c (S/n)
  exact fit.cell hΩ (div_pos hd.positive (Nat.cast_pos.mpr hn)) (ha q).1 (ha q).2
    (hstep j q) (hstep (j+1) q)

end SwitchedData
end LocalizedBoundary
