module

public import SingleControl.PulseLocalFixed

/-!
# Local balances on the actual pulse schedule
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 900000

variable {L δ x y T Δ C K M A₀ B₀ : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ} {d : ListData m}
  {N : ℕ → ℕ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)} {l : VelocityInterpolation (interior A) K}
  {X₀ : H (interior A)} {F : Load (interior A) T}
  {b : ℝ} {body : Lp (H (interior A)) 2 (time T)}
  {B : V (interior A) T →L[ℝ] Load (interior A) T}

namespace LocalPath

theorem fine_grid (d : ListData m) : ∀ᶠ r : ℝ in 𝓝[>] 0, d.Fine r := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id (x := 𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun r => r*(d.G+1)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const ((d.G+1)^2)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    ha.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / (2 * (m+1))))] with r h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

def largest (d : ListData m) (C M D : ℝ) :=
  max C (max M (max D (max (d.G+1) d.coefficient)))

theorem prepare (dom : Domain (interior A) Γ)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (ha : 0 ≤ A₀)
    (hw : 0 ≤ x) (hs : T-Δ ≤ x) (hy : y ≤ T) (h₀ : ∀ n, 0 < h n)
    (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h atTop (𝓝 0))
    (v : ℕ → V (interior A) T)
    (q : ∀ n, LocalPath dom T (lag m) (h n) A₀ C M (d.slots (n := N n) x (h n) (h₀ n))
      (Z n) l (F+B (v n)) (v n)) :
    ∃ (k : ℕ) (H : ℝ)
      (a : ∀ n, FixedMesh dom T Δ (lag m) (h (n+k)) (sampleFactor (lag m) A₀) H
        (d.slots (n := N (n+k)) x (h (n+k)) (h₀ (n+k))) (Z (n+k))
        l (F+B (v (n+k))) (v (n+k))),
      (∀ n, (a n).W = (q (n+k)).W) ∧ (∀ n, (a n).moved = (a n).old) ∧
      (∀ n, ∀ i, ⇑((a n).incoming i) =ᵐ[volume.restrict (interior A)]
        (q (n+k)).flow i (ListData.ending x (h (n+k)) i)) := by
  have hr₀ := Flux.nonlinear dom C M hc hm
  let D := hr₀.choose
  have hD : ResidualCost dom C M D := hr₀.choose_spec.2
  let H := largest d C M D
  have hC : C ≤ H := le_max_left _ _
  have hh := hc.trans hC
  have hM : M ≤ H := le_max_of_le_right (le_max_left _ _)
  have hd : D ≤ H := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hg : max (d.G+1) d.coefficient ≤ H :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hht : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall h₀⟩
  have hk' := eventually_atTop.mp (hht.eventually
    ((fine_grid d).and (fits_small (lag m) A₀ D H)))
  let k := hk'.choose
  have hk := hk'.choose_spec
  have hh' (n : ℕ) := hk (n+k) (Nat.le_add_left _ _)
  have he (n : ℕ) := (hn (n+k)).trans_le hy
  have hr (n : ℕ) (i : Fin (N (n+k)) × Fin m) :
      (d.slots x (h (n+k)) (h₀ (n+k)) i).r ≤ H*h (n+k) := by
    rw [mul_comm H]
    exact (d.radius_bounds x (h₀ (n+k)) (hh' n).1.1 i).2.trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hg) (h₀ _).le)
  have hb (n : ℕ) (i : Fin (N (n+k)) × Fin m) :
      (d.slots x (h (n+k)) (h₀ (n+k)) i).bound ≤ H*h (n+k) := by
    rw [mul_comm H]
    exact (d.slot_bound x _ (hh' n).1.1 i).trans
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hg) (h₀ _).le)
  have hv (n : ℕ) := (q (n+k)).fixed (lag_le m) hc ha (D := D) hD hh hM hd hC (hh' n).2
    (d.packed (h₀ _) (hh' n).1 hw hs (he n)) (scheduled d (h₀ _) (hh' n).1 hw (he n))
    (hr n) (hb n)
  let a (n : ℕ) := (hv n).choose
  have hq (n : ℕ) := (hv n).choose_spec
  refine ⟨k,H,a,fun n => (hq n).1,fun n => (hq n).2.1,?_⟩
  intro n i
  rw [(hq n).2.2]
  exact ((q (n+k)).packet i).represents _ ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩

end LocalPath
end SingleControl.Pulse.Cartesian
