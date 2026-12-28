module
public import Boundary.ReferenceWindow
import Mathlib.Tactic.Positivity

/-!
# Comparison windows for transported labels

At each regular terminal point the radius of a reference tube can be
fixed along the sequence of parameters. Choose a single smaller constant
for the permitted integrated drift error and for the exponential decay.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Filter Spatial
open scoped Topology

theorem label_windows {Ω : Set Plane} (ho : IsOpen Ω) {V : ℝ → Plane → Vec}
    {D : ℝ → Drift Ω} {e : ℝ → ℝ → ℝ} {C S ν : ℝ} {f : ℝ → ℝ → Plane → ℝ}
    {k : ℝ → Scalar Ω} {q : TestSpace Ω}
    (hg : ∀ u : ℕ → ℝ, LabelGeometry S V q (fun n => f (u n)) (fun n => k (u n)))
    (hν : 0 < ν) (hC : 0 ≤ C)
    (hd : ∀ᶠ δ in 𝓝[>] 0, NearDrift (D δ) V (e δ) C S) :
    TransportWindows ν S D f e q k := by
  intro u hu
  filter_upwards [hg u] with x hx
  intro η hη
  obtain ⟨L,r,hL,hr,hs⟩ := hx η hη
  let c := Real.exp (-((3+L)*S)) / 2
  have hc : 0 < c := by unfold c; positivity
  let d := min (c*r / (C+1)) ((3/4)*(c*r)^2 / ν)
  have hpos : 0 < d := by unfold d; positivity
  refine ⟨d,hpos,?_⟩
  have hu₀ : Tendsto u atTop (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
  have hsmall : ∀ᶠ n in atTop, 2*(u n*ν) < (c*r)^2 := by
    have h := (hu₀.mul_const ν).const_mul 2
    simp only [zero_mul,mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hu.eventually hd,hu.eventually self_mem_nhdsWithin,hsmall] with n hn hun hk
  have hp : 0 < u n := hun
  intro he
  have hbound : C * accumulated (e (u n)) S ≤ c*r := calc
    _ ≤ C*d := mul_le_mul_of_nonneg_left he.le hC
    _ ≤ (C+1)*d := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos.le
    _ ≤ c*r := by
      rw [mul_comm]
      exact (le_div_iff₀ (show 0 < C+1 by positivity)).mp (min_le_left _ _)
  have hdec : d / u n ≤ (3/4)*(c*r)^2 / (u n*ν) := by
    rw [div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right (min_le_right _ _) hp.le
  exact (hs n).window ho hn le_rfl hC hr hbound hk.le
    ((le_div_iff₀ (mul_pos hp hν)).mp hdec) (mul_pos hp hν)

end LocalizedBoundary
