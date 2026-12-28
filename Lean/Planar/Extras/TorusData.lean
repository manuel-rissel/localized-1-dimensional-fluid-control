module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.Strong
public import Planar.Periodic.LowOrder
public import Planar.Extras.TorusData.Stability

/-! # Lemmas A.1(ii) and A.2 on the torus -/

@[expose] public noncomputable section
namespace Planar.Extras.TorusData

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev PhysicalForcedReference PhysicalObservations EnergyApproximation
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

def Goal : Prop :=
  ∀ {m : ℕ} {ν T : ℝ} {x : L2} {f : ℝ → L2}, 1 ≤ m → 0 < ν → 0 < T →
    Data m T x f →
    (∃ u, Solution ν T x f u) ∧
    ∀ u, Solution ν T x f u →
      (∀ w, Solution ν T x f w → EqOn u w (Icc 0 T)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ b ∈ Icc (0:ℝ) T,
        (0 < b ∨ MemHs j x) → StrongOn j b T u) ∧
      ∀ (y : ℕ → L2) (g v : ℕ → ℝ → L2),
        (∀ n, Data m T (y n) (g n)) →
        (∀ n, Solution ν T (y n) (g n) (v n)) →
        Tendsto y atTop (𝓝 x) →
        Tendsto (fun n => ∫ t in Icc 0 T, hsNorm (m-1) (g n t - f t) ^ 2) atTop (𝓝 0) →
        Stable 0 0 T v u ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ b ∈ Icc (0:ℝ) T,
          (0 < b ∨ (MemHs j x ∧ (∀ n, MemHs j (y n)) ∧
            Tendsto (fun n => hsNorm j (y n - x)) atTop (𝓝 0))) → Stable j b T v u

/-- The force difference and both solution differences in the stability
assertion have the stated Sobolev orders. This also covers j = 0 and
b = 0 since every L² class has order zero. -/
theorem difference_regularity {m j : ℕ} {ν T b : ℝ} {x y : L2} {f g u v : ℝ → L2}
    (hj : j ≤ m) (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hd : Data m T x f) (hD : Data m T y g)
    (hu : Solution ν T x f u) (hv : Solution ν T y g v)
    (hs : 0 < b ∨ (MemHs j x ∧ MemHs j y)) :
    MemL2Hs (m-1) T (fun t => g t - f t) ∧
    (∀ t ∈ Icc b T, MemHs j (v t - u t)) ∧
    (∀ᵐ t ∂volume.restrict (Icc b T), MemHs (j+1) (v t - u t)) ∧
    IntegrableOn (fun t => hsNorm (j+1) (v t - u t) ^ 2) (Icc b T) := by
  have su := strong_solution hj hν hT hb hd hu (hs.imp_right And.left)
  have sv := strong_solution hj hν hT hb hD hv (hs.imp_right And.right)
  have h := sv.difference su
  have hg : Square (m-1) (volume.restrict (Icc 0 T)) g := hD.2.1
  exact ⟨hg.sub (v := f) hd.2.1, h.1, h.2.2⟩

/-- Existence, uniqueness, regularity and simultaneous continuous
dependence, with the minimal forcing order also at m = 1. -/
theorem lemma_A_1_ii_and_A_2 : Goal := by
  intro m ν T x f _ hν hT hd
  refine ⟨Planar.Periodic.energy_existence hν hT hd.1 hd.2.1 hd.2.2, ?_⟩
  intro u hu
  refine ⟨fun _ hw => Planar.Periodic.order_one_unique hν hT (force_zero hd.2.1) hd.2.2 hu hw,
    fun _ _ hj _ hb => strong_solution hj hν hT hb hd hu, ?_⟩
  intro y g v hD hv hy hg
  refine ⟨energy_data_stability (Nat.zero_le m) hν hT ⟨le_rfl, hT.le⟩
    (.inr rfl) hd hu hD hv hy hg, ?_⟩
  intro j _ hj b hb hs
  rcases hs with hp | ⟨hx, hy', hyx⟩
  · exact energy_data_stability hj hν hT hb (.inl hp) hd hu hD hv hy hg
  · exact data_stability hj hν hT hb (.inr rfl) hx hd hu hD hv hy' hyx hg

end Planar.Extras.TorusData
