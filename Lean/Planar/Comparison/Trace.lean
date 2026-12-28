module

public import Planar.Comparison.Slices
public import Boundary.WallPath
public import Boundary.Contact

/-! # Transfer of a uniform bound to a Dirichlet trace -/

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

open InletProof

/-- On a smooth wall a uniform interior bound passes to the trace,
including at the endpoints of the inlet. -/
theorem trace_bound (dom : Domain Ω Γ) {v : Scalar Ω} {G : H Ω} {g : Plane → ℝ}
    (hv : LiftGraph v G g) (h : ∀ᵐ x ∂μΩ, |v x| ≤ M) (z : Plane) (hz : z ∈ frontier Ω) :
    |g z| ≤ M := by
  obtain ⟨hg,r,Z,hr,he,_⟩ := hv
  by_contra! hbad
  obtain ⟨ρ,hρ,h₀,hne,hs⟩ := dom.smooth z hz
  let d := (|g z| - M) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hbad)
  have hc := hg.continuous.abs.continuousAt.eventually
    (lt_mem_nhds (show M + d < |g z| by unfold d; linarith))
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (hs.and hc)
  let u := Ω.indicator (⇑r)
  have hu : ∀ᵐ p : Plane, p ∈ ball z R →
      (ρ p < 0 → d ≤ |u p|) ∧ (0 ≤ ρ p → u p = 0) := by
    filter_upwards [(ae_restrict_iff' dom.isOpen.measurableSet).mp (h.and he)] with p hp
    intro hmem
    obtain ⟨hΩ,hbig⟩ := hsub hmem
    constructor
    · intro hn
      have hi := hΩ.mpr hn
      obtain ⟨hv,heq⟩ := hp hi
      rw [show u p = r p from indicator_of_mem hi _]
      have ht := abs_sub (v p) (r p)
      rw [show v p - r p = g p by rw [heq]; ring] at ht
      linarith
    · exact fun hn => indicator_of_notMem (fun hm => hn.not_gt (hΩ.mp hm)) _
  have hline {p : ℝ → Plane} {v : Plane} {t : ℝ} (hp : ContDiff ℝ ∞ p)
      (hp' : HasDerivAt p v t) (he : p t = z) (hn : fderiv ℝ ρ z v ≠ 0) :
      map (ρ ∘ p) (𝓝 t) = 𝓝 (ρ z) := by
    have h' := (hρ.differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t hp'
    rw [← he] at hn ⊢
    exact ((hρ.comp hp).contDiffAt.hasStrictDerivAt' h' (by simp)).map_nhds_eq hn
  by_cases h₁ : fderiv ℝ ρ z (0,1) ≠ 0
  · have hh := hline (p := fun t => (z.1,t)) (contDiff_const.prodMk contDiff_id)
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' _)) rfl h₁
    exact slice_contradiction (graph_vertical dom hr) hρ.continuous h₀ hd hh hR hu
  have h₂ : fderiv ℝ ρ z (1,0) ≠ 0 := by
    intro h'
    exact hne (by rw [Spatial.gradient,h',not_not.mp h₁]; simp)
  have hh := hline (p := fun t => (t,z.2)) (contDiff_id.prodMk contDiff_const)
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ z.2)) rfl h₂
  refine slice_contradiction (z := z.swap) (ρ := ρ ∘ Prod.swap) (graph_horizontal dom hr)
    (hρ.continuous.comp continuous_swap) h₀ hd hh hR ?_
  have hswap : MeasurePreserving (Prod.swap : Plane → Plane) volume volume :=
    Measure.measurePreserving_swap
  filter_upwards [hswap.quasiMeasurePreserving.ae hu] with p hp
  intro hmem
  apply hp
  rw [mem_ball,Prod.dist_eq] at hmem ⊢
  exact (max_comm _ _).trans_lt hmem

theorem trace_bound_ae (dom : Domain Ω Γ) (p : WallPath κ S D u W f)
    (h : ∀ᵐ t ∂τ, ∀ᵐ x ∂μΩ, |u t x| ≤ M) :
    ∀ᵐ t ∂τ, ∀ x ∈ frontier Ω, |f t x| ≤ M := by
  filter_upwards [p.gradient,h] with t ht hu
  exact trace_bound dom ht hu

end Planar.Comparison
