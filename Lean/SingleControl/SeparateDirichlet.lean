module
public import SingleControl.SeparateFamily
public import Planar.ArcProof.Densities
public import Boundary.UnconditionalLifts
public import Boundary.HarmonicPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Dirichlet solutions in the prescribed two-arc geometry -/
@[expose] public noncomputable section
namespace SingleControl.Separate
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Inlet
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {I : Set ℝ} {s : ℝ}

theorem inlet_label (hs : s ∈ Ioo 0 c.L) :
    ∃ y ∈ Ioo (1:ℝ) 2, c.inletPos y = s := by
  have h : c.inletPos (1+s/c.L) = s := by
    simp only [Arcs.inletPos,add_sub_cancel_left]
    field_simp [c.pos.ne']
  exact ⟨_,c.inlet_iff.mp (h.symm ▸ hs),h⟩

/-- The unscaled physical stream trace is pulled back by composition.
There is no Jacobian multiplier for scalar Dirichlet data. -/
theorem extend_inlet (dom : Domain Ω Γ) {φ : ℝ → ℝ} (hφ : Trace c φ) :
    ∃ g : Switched.Stream, g.Harmonic Ω ∧
      (∀ y ∈ Ioo 0 c.L, g.ψ (c.ξ y) = φ y) ∧
      ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → g.ψ x = 0 := by
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  have hz (y : ℝ) (hy : y ∉ Icc (1:ℝ) 4) : (φ ∘ c.inletPos) y = 0 :=
    hφ.off _ fun h => hy ⟨(c.inlet_iff.mp h).1.le,by linarith [(c.inlet_iff.mp h).2]⟩
  obtain ⟨f,hf,hw,ho⟩ := d.extend_trace (hφ.smooth.comp c.inlet_smooth) hz
  obtain ⟨g,hg,he⟩ := dom.dirichlet_solver ⟨f,hf⟩
  refine ⟨g,hg,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,heq⟩ := inlet_label hy
    have hz' : z ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have h := hw z hz'
    rw [hd.inlet _ (Ioo_subset_Icc_self hz),Function.comp_apply,heq] at h
    exact (he (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self hy)))).trans h
  · intro x hx h
    refine (he hx).trans ?_
    change f x = 0
    by_cases hi : x ∈ d.ξ '' Ioo (0:ℝ) 5
    · obtain ⟨y,hy,rfl⟩ := hi
      rw [hw _ hy]
      exact hφ.off _ fun hh =>
        h ⟨_,hh,(hd.inlet _ (Ioo_subset_Icc_self (c.inlet_iff.mp hh))).symm⟩
    exact (ho x hx hi).self_of_nhds

namespace Level

theorem data_trace (q : Level I) (p : Densities c) : Trace c (q.data p) :=
  ⟨q.data_smooth p,fun y hy => by simp [data,p.in_off y hy]⟩

def lift (dom : Domain Ω Γ) (p : Densities c) (q : Level I) : Switched.Stream :=
  (extend_inlet dom (q.data_trace p)).choose

theorem lift_spec (dom : Domain Ω Γ) (p : Densities c) (q : Level I) :
    (lift dom p q).Harmonic Ω ∧
    (∀ y ∈ Ioo 0 c.L, (lift dom p q).ψ (c.ξ y) = q.data p y) ∧
    ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → (lift dom p q).ψ x = 0 :=
  (extend_inlet dom (q.data_trace p)).choose_spec

end Level

/-- The complete first flux profile with sign reversed, including its
zero value away from the two gates and zero normal flow off the chart. -/
def Normal (p : Densities c) (ψ : Switched.Stream) : Prop :=
  ∃ d : Chart Ω (frontier Ω), c.Aligned d ∧ ψ.Realizes d (-@GatePair.P₁ p.gates)

theorem normal_exists (dom : Domain Ω Γ) (p : Densities c) :
    ∃ ψ : Switched.Stream, Normal p ψ := by
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  let pa : GatePair := p.gates
  have hs : tsupport (-GatePair.P₁) ⊆ Icc (1:ℝ) 4 := by
    rw [tsupport_neg]
    exact GatePair.P₁_localized
  have hz : (∫ y, ((-GatePair.P₁) y).1) = 0 := by
    simp only [Pi.neg_apply,Prod.fst_neg,integral_neg,GatePair.P₁_flux,neg_zero]
  obtain ⟨ψ,hψ,hf,ho⟩ := d.harmonic_profile_stream hd.oriented dom.dirichlet_solver
    GatePair.P₁_smooth.neg hs hz
  exact ⟨ψ,d,hd,hψ,hf,ho⟩

def normalStream (dom : Domain Ω Γ) (p : Densities c) : Switched.Stream :=
  (normal_exists dom p).choose

theorem normal_spec (dom : Domain Ω Γ) (p : Densities c) : Normal p (normalStream dom p) :=
  (normal_exists dom p).choose_spec

theorem Normal.harmonic {p : Densities c} {ψ : Switched.Stream} (h : Normal p ψ) :
    ψ.Harmonic Ω := by
  obtain ⟨d,_,hψ⟩ := h
  exact hψ.harmonic

theorem Jgrad_eq (f : Plane → ℝ) (x : Plane) :
    Jgrad f x = vector (Extension.field f x) := by
  ext i
  fin_cases i <;> simp [Jgrad,vector,Extension.field]

/-- Differentiate the alignment itself, since the label chart and
the physical inlet have separate length fields. -/
theorem aligned_rate {d : Chart Ω (frontier Ω)} (hd : c.Aligned d)
    {y : ℝ} (hy : y ∈ Ioo (1:ℝ) 2) : d.rate y = c.L := by
  have hy' := Ioo_subset_Icc_self hy
  have h₅ : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have he : d.ξ =ᶠ[𝓝 y] c.ξ ∘ c.inletPos :=
    (isOpen_Ioo.eventually_mem hy).mono fun _ hz => hd.inlet _ (Ioo_subset_Icc_self hz)
  have hu : HasDerivAt c.inletPos c.L y :=
    (((hasDerivAt_id' y).sub_const 1).const_mul c.L).congr_deriv (mul_one _)
  have hv := ((c.smooth.differentiable (by simp) _).hasDerivAt.scomp y hu).deriv
  have h := d.speed y h₅
  obtain ⟨ρ,_,_,hn,_,hN⟩ := c.normal _ (Or.inl (c.inlet_mem hy'))
  rw [he.deriv_eq,hv,Arc.vector_smul,c.oriented _ (Or.inl (c.inlet_mem hy')),
    norm_smul_of_nonneg c.pos.le,Arc.turn_norm,hN,
    norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn),mul_one] at h
  exact h.symm

theorem Normal.inward {p : Densities c} {ψ : Switched.Stream} (h : Normal p ψ)
    (hs : s ∈ Ioo 0 c.L) :
    (components c (Jgrad ψ.ψ) s).2 = -p.u s := by
  obtain ⟨d,hd,hψ⟩ := h
  obtain ⟨y,hy,he⟩ := inlet_label hs
  have hy' := Ioo_subset_Icc_self hy
  have h₅ : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have ho : @GatePair.g p.gates y = 0 :=
    @GatePair.g_off p.gates y (fun h => by linarith [h.1,hy.2])
  have hf : Transit.dot (d.n y 0,d.n y 1) (Extension.field ψ.ψ (d.ξ y)) =
      -(@GatePair.g p.gates y - c.L * p.u (c.inletPos y)) / d.rate y := hψ.flux y h₅
  rw [ho,hd.normal _ hy',hd.inlet _ hy',he,aligned_rate hd hy,zero_sub,neg_neg,
    mul_div_cancel_left₀ _ c.pos.ne'] at hf
  unfold components
  rw [Jgrad_eq,inner_neg_right]
  simpa [Transit.dot,PiLp.inner_apply,Fin.sum_univ_two,vector] using congrArg Neg.neg hf

theorem Normal.derivative {p : Densities c} {ψ : Switched.Stream} (h : Normal p ψ)
    (y : ℝ) (hy : y ∈ Ioo 0 c.L) :
    deriv (ψ.ψ ∘ c.ξ) y = -p.u y :=
  (inward_Jgrad ψ.smooth hy).symm.trans (h.inward hy)

/-- Measured tangential component of the inward lift. -/
def Y (dom : Domain Ω Γ) (p : Densities c) :=
  tangentialY c (normalStream dom p).ψ

def streams (dom : Domain Ω Γ) (p : Densities c) (q : Level I) :=
  (Level.lift dom p q).ψ

def V (dom : Domain Ω Γ) (p : Densities c) (k : Probe I) :=
  Probe.wall c (streams dom p) k

theorem X_normalization (dom : Domain Ω Γ) {p : Densities c} {t : ℝ}
    (B : Band p t) (i : Fibre p t) (hs : s ∈ Ioo B.low B.high) :
    B.Xtest i (Y dom p) s =
      B.probe i (components c (Jgrad (normalStream dom p).ψ)) s :=
  Xtest_physical B i (normalStream dom p).smooth (normal_spec dom p).derivative hs

theorem V_normalization (dom : Domain Ω Γ) {p : Densities c} {t : ℝ}
    (B : Band p t) (i : Fibre p t) (k : Probe I) (u : ℝ) :
    B.probe i (V dom p k) u =
      (deriv p.u (B.a i u) *
        ⟪Probe.field (streams dom p) k (c.ξ (B.a i u)),turn (c.n (B.a i u))⟫_ℝ,
       |deriv p.u (B.a i u)| *
        ⟪Probe.field (streams dom p) k (c.ξ (B.a i u)),-c.n (B.a i u)⟫_ℝ) := rfl

end SingleControl.Separate
