module

public import SingleControl.Moment
public import Planar.ArcProof.Traces
public import Planar.InletProof.ArcIntegral
import Mathlib.Tactic.FieldSimp

/-! # Single-amplitude wall data and their weak Green identities

The physical statement uses the original arclength parameters. The change to
a chart with unit label intervals affects neither the actual flux nor the
vorticity. In the analytic solver the first channel is identically zero.
-/
@[expose] public noncomputable section

namespace SingleControl.Wall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open scoped Topology ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c)
variable {φ : ℝ → ℝ} {ν T ζ b : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ}

structure Admissible (T b ζ : ℝ) (α : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ α
  compact : HasCompactSupport α
  support : tsupport α ⊆ Ioo b T
  zero : (∫ t in (0:ℝ)..T, α t) = 0
  small : ∀ t ∈ Icc (0:ℝ) T, |∫ s in (0:ℝ)..t, α s| < ζ

/-- Explicit weak formulation. The same coefficient occurs in both Green formulas. -/
structure Motion (φ : ℝ → ℝ) (ν T : ℝ) (F : ℝ → H Ω) (α : ℝ → ℝ) where
  U : ℝ → H Ω
  u : ℝ → H1 Ω
  vort : ℝ → Scalar Ω
  Dvort : Fin 2 → ℝ → Scalar Ω
  continuous : ContinuousOn U (Icc 0 T)
  energy : MemLp u 2 (volume.restrict (Ioo 0 T))
  value : ∀ t ∈ Ioc 0 T, (u t).val 0 = U t
  curl : ∀ t ∈ Ioc 0 T, IsCurl (u t) (vort t)
  curl_continuous : ContinuousOn vort (Ioc 0 T)
  curl_energy : ∀ a : ℝ, 0 < a → ∀ i, MemLp (Dvort i) 2 (volume.restrict (Ioo a T))
  momentum : Momentum ν T U u F
  normal : ∀ t ∈ Icc 0 T, ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x in Ω, ⟪gradient ψ x, U t x⟫_ℝ) =
      ∫ y in region c, ψ (c.ξ y) * (α t * (p.v y - p.u y))
  vorticity : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ (i : Fin 2) (ψ : Plane → ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x in Ω, vort t x * fderiv ℝ ψ x (axis i) + Dvort i t x * ψ x) =
      ∫ y in region c, ψ (c.ξ y) * c.n y i * (α t * φ y)

def Ends (φ : ℝ → ℝ) (ν T : ℝ) (x : H Ω) (F : ℝ → H Ω) (α : ℝ → ℝ) (y : X Ω) : Prop :=
  ∃ s : Motion p φ ν T F α, s.U 0 = x ∧ s.U T = val Ω y

def Reach (φ : ℝ → ℝ) (ν T b ζ : ℝ) (x : H Ω) (F : ℝ → H Ω) : Set (X Ω) :=
  {y | ∃ α, Admissible T b ζ α ∧ Ends p φ ν T x F α y}

/-- The requested wall conclusion with any lower endpoint b, including zero. -/
def Controls (φ : ℝ → ℝ) : Prop :=
  ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) →
    ∀ k : ℕ, 1 ≤ k → ∀ L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k), ∀ v : X Ω,
    ∃ y ∈ Reach p φ ν T b ζ x F, ‖y-v‖ < ε ∧ L y = L v

def BoundaryStatement : Prop :=
  ∀ Ω Γ : Set Plane, Domain Ω Γ → ∀ c : Arcs Ω Γ, ∀ p : Densities c, Controls p p.u

/-- Constant normal ratios fail the two-profile inlet criterion. -/
theorem proportional_not_saturating (r : ℝ) (φ : ℝ → ℝ) :
    ¬ Saturates p (r • Planar.Wall.q₀ p.u p.v) φ := by
  intro h
  have he (y : ℝ) (hy : y ∈ Ioo 0 c.L) :
      (r • Planar.Wall.q₀ p.u p.v) y / Planar.Wall.q₀ p.u p.v y = r := by
    have hv := p.out_off y (fun hz => by linarith [hy.2,hz.1,c.gap])
    have hn : Planar.Wall.q₀ p.u p.v y ≠ 0 := by
      simp [Planar.Wall.q₀,hv,(p.in_pos y hy).ne']
    exact mul_div_cancel_right₀ r hn
  obtain ⟨a,ha,hb⟩ := exists_between c.pos
  obtain ⟨b,hc,hd⟩ := exists_between hb
  have hi : a ∈ Ioo 0 c.L := ⟨ha,hb⟩
  have hj : b ∈ Ioo 0 c.L := ⟨ha.trans hc,hd⟩
  rcases h.2.2.2.2.2.2.1 with hm | hm
  · exact (hm hi hj hc).ne ((he a hi).trans (he b hj).symm)
  · exact (hm hi hj hc).ne ((he b hj).trans (he a hi).symm)

theorem whole_wall (dom : Domain Ω Γ) : Domain Ω (frontier Ω) := by
  obtain ⟨U,_,he⟩ := dom.arc
  have hs : Γ ⊆ frontier Ω := by rw [he]; exact inter_subset_right
  exact ⟨dom.isOpen,dom.bounded,dom.nonempty,dom.simplyConnected,dom.smooth,
    ⟨univ,isOpen_univ,(univ_inter _).symm⟩,dom.accessible.mono hs⟩

theorem on_arcs (h : Trace c φ) : OnArcs c φ :=
  ⟨h.smooth,fun y hy => h.off y (fun hx => hy (Or.inl hx))⟩

theorem pull_inlet_zero (h : Trace c φ) (y : ℝ) (hy : y ∉ Ioo (1:ℝ) 2) :
    pull c φ y = 0 := by
  by_cases ho : y ∈ Ioo (3:ℝ) 4
  · have he := h.off (c.outletPos y) (fun h' => by
      linarith [h'.2,(c.outlet_iff.mpr ho).1,c.gap])
    rw [pull_outlet _ _ ho,he,mul_zero]
  exact pull_off _ _ (by simp [hy,ho])

theorem pull_ne (h : Trace c φ) (hne : ∃ z, φ z ≠ 0) :
    ∃ y, pull c φ y ≠ 0 := by
  obtain ⟨z,hz⟩ := hne
  have hm : z ∈ Ioo 0 c.L := by_contra fun h' => hz (h.off z h')
  have he : c.inletPos (Planar.Wall.label c.L z) = z := by
    simp only [Arcs.inletPos,Planar.Wall.label,add_sub_cancel_left]
    field_simp [c.pos.ne']
  refine ⟨Planar.Wall.label c.L z,?_⟩
  rw [pull_inlet _ _ (c.inlet_iff.mp (by rwa [he])),he]
  exact mul_ne_zero c.pos.ne' hz

/-- A single normalized channel of the analytic solver. Using 3/2 permits a
constant ratio strictly between 1 and 2. No injectivity is assumed. -/
def gate (h : Trace c φ) (hne : ∃ z, φ z ≠ 0) :
    SecondGate (@GatePair.f p.gates) (@GatePair.g p.gates) :=
  let _ : GatePair := p.gates
  { q := fun y => 3/2 * (GatePair.g y - GatePair.f y)
    v := pull c ((3/2:ℝ) • φ)
    r := fun _ => 3/2
    q_smooth := contDiff_const.mul (GatePair.g_smooth.sub GatePair.f_smooth)
    v_smooth := ((on_arcs h).scale _).pull_smooth
    r_continuous := continuous_const
    r_mem := fun _ _ => by constructor <;> norm_num
    q_in := fun y hy => by
      rw [GatePair.g_off y (by rintro ⟨hl,_⟩; linarith [hy.2]),zero_sub,mul_neg]
    q_out := fun y hy => by
      rw [GatePair.f_off y (by rintro ⟨_,hr⟩; linarith [hy.1]),sub_zero]
      constructor <;> linarith [GatePair.g_pos y hy]
    q_off := fun y hy => by
      simp [GatePair.f_off y (fun hx => hy (Or.inl hx)),GatePair.g_off y (fun hx => hy (Or.inr hx))]
    v_off := fun y hy => by
      rw [map_smul,Pi.smul_apply,pull_inlet_zero h _ hy,smul_zero]
    v_ne := by
      obtain ⟨z,hz⟩ := pull_ne h hne
      refine ⟨z,?_⟩
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      exact mul_ne_zero (by norm_num) hz
    q_flux := by
      rw [integral_const_mul,integral_sub GatePair.g_integrable GatePair.f_integrable,
        GatePair.g_mass,GatePair.f_mass,sub_self,mul_zero] }

@[instance_reducible] def pair (h : Trace c φ) (hne : ∃ z, φ z ≠ 0) : GatePair :=
  { p.gates with extra := some (gate p h hne) }

end SingleControl.Wall
