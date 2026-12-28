module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Comparison.Arrival
public import Planar.Comparison.Scale

/-! # Comparison along trajectories on an arbitrary time interval -/

@[expose] public noncomputable section
namespace Planar.Comparison
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {A B C L M R S T δ κ ν r q η a b : ℝ}
  {z : Scalar Ω} {e : ℝ → ℝ} {V : ℝ → Plane → Vec} {D : Drift Ω}
  {u : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
open Metric

open Layers

def Recovers (v : Scalar Ω) (x : Plane) : Prop :=
  ∀ (a b : ℝ) (U : Set Plane), U ∈ 𝓝 x →
    (∀ᵐ y ∂μΩ, y ∈ U → |v y - a| ≤ b) → |v x - a| ≤ b

/-- The moving-ball proof only needs recovery of essential bounds
at the specified terminal point. -/
theorem comparison_at (dom : Domain Ω Γ) (g : TimedFlow V)
    (hv : ContDiff ℝ ∞ (fun p : ℝ × Plane => V p.1 p.2)) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Drift Ω} {e : ℝ → ℝ}, NearDrift D V e 1 S →
    ∀ {a b κ M η r : ℝ}, 0 ≤ a → a ≤ b → b ≤ S → 0 < κ → 0 ≤ M → 0 ≤ η → 0 < r →
    ∀ {u : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ},
    WallPath κ (b-a) (fun s => D (a+s)) u W f →
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (b-a)), ∀ᵐ y ∂μΩ, |u t y| ≤ M) →
    ∀ {x : Plane}, x ∈ Ω → Recovers (u (b-a)) x →
    (∀ᵐ y ∂μΩ, arrival g a b x 0 y < r → |u 0 y| ≤ η) →
    ∀ {σ : Measure Plane}, FullWall Ω σ →
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (b-a)), ∀ᵐ y ∂σ,
      arrival g a b x t y < r → |f t y| ≤ η) →
    |u (b-a) x| ≤ η + 4*M*Real.exp (-penalty C r (accumulated e b - accumulated e a) κ) := by
  obtain ⟨L,H,hL,hH,hg⟩ := arrival_constants dom g hv hS
  let A := H / shrink L S
  have hA : 0 < A := div_pos hH (shrink_pos L S)
  let C := A + 4*A^2
  refine ⟨C,by unfold C; positivity,?_⟩
  intro D e hd a b κ M η r ha hab hb hk hM hη hr u W f p hu x hx hl hi σ hσ hf
  rcases hab.eq_or_lt with h|h
  · subst b
    rw [sub_self] at hl ⊢
    have hn : arrival g a a x 0 x < r := by simpa [arrival,g.identity] using hr
    have he := hl 0 η {y | arrival g a a x 0 y < r}
      ((continuous_arrival g a a x 0).continuousAt (gt_mem_nhds hn))
      (hi.mono (fun _ h hy => by rw [sub_zero]; exact h hy))
    rw [sub_zero] at he
    exact he.trans (le_add_of_nonneg_right (by positivity))
  have ht := sub_pos.mpr h
  have h₀ := every_slice ht p.continuous hu 0 (left_mem_Icc.mpr ht.le)
  have h₁ := every_slice ht p.continuous hu (b-a) (right_mem_Icc.mpr ht.le)
  have hd' := near_shift hd ha hb
  rw [← accumulated_shift hd ha hab hb]
  have hE := accumulated_nonneg hd' (right_mem_Icc.mpr ht.le)
  have hR := scale_bound hH hL hr (show b-a ≤ S by linarith)
  rcases scales (C := C) hA hr hE hk hR (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left hA.le) with hs|⟨he,hs,hdc⟩
  · have hx' := hl 0 M univ univ_mem
      (h₁.mono fun _ h _ => by rwa [sub_zero])
    rw [sub_zero] at hx'
    exact hx'.trans ((small_penalty hs hM).trans (le_add_of_nonneg_left hη))
  obtain ⟨j,hj,hM',hη'⟩ := lateral dom p hM hη hu (continuous_arrival g a b x) hσ hf
  have hsee := hg ha hab hb x hx hi (fun t _ => hη' t)
  have hw := Sees.window dom.isOpen hsee hd' le_rfl zero_le_one (div_pos hr hH)
    (by rw [one_mul]; exact he) hs hdc hk
  have hcmp := hj.compare_at dom hk hM h₀ (fun t _ => hM' t)
    (right_mem_Icc.mpr ht.le) (hl) 0 η _ (by simpa using hM) hη hw
  rw [sub_zero] at hcmp
  exact hcmp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith) (Real.exp_pos _).le))

/-- Gaussian comparison along a wall path. The wall path and its trace use the local clock t↦a+t.
The velocity discrepancy and its primitive use the full clock. The
terminal point is any interior Lebesgue point of the solution. The
wall measure can be any measure of full support on the boundary. -/
theorem gaussian_wall_comparison (dom : Domain Ω Γ) (g : TimedFlow V)
    (hv : ContDiff ℝ ∞ (fun p : ℝ × Plane => V p.1 p.2)) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Drift Ω} {e : ℝ → ℝ}, NearDrift D V e 1 S →
    ∀ {a b κ M η r : ℝ}, 0 ≤ a → a ≤ b → b ≤ S → 0 < κ → 0 ≤ M → 0 ≤ η → 0 < r →
    ∀ {u : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ},
    WallPath κ (b-a) (fun s => D (a+s)) u W f →
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (b-a)), ∀ᵐ y ∂μΩ, |u t y| ≤ M) →
    ∀ {x : Plane}, x ∈ Ω → LebesguePoint (u (b-a)) x →
    (∀ᵐ y ∂μΩ, arrival g a b x 0 y < r → |u 0 y| ≤ η) →
    ∀ {σ : Measure Plane}, FullWall Ω σ →
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (b-a)), ∀ᵐ y ∂σ,
      arrival g a b x t y < r → |f t y| ≤ η) →
    |u (b-a) x| ≤ η + 4*M*Real.exp (-penalty C r (accumulated e b - accumulated e a) κ) := by
  obtain ⟨C,hC,h⟩ := comparison_at dom g hv hS
  refine ⟨C,hC,?_⟩
  intro D e hd a b κ M η r ha hab hb hk hM hη hr u W f p hu x hx hl hi σ hσ hf
  exact h hd ha hab hb hk hM hη hr p hu hx (hl.recover dom hx) hi hσ hf

end Planar.Comparison
