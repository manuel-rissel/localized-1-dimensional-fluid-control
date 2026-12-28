module

public import SingleControl.PulsePhysicalLoad
public import SingleControl.PulseCorrected
public import SingleControl.PulseVariableFixed
import Mathlib.Tactic.Positivity

/-!
# Uniform removal of the physical packet train

The threshold for the mesh and the a priori bounds are independent of
the chosen initial velocity, forcing, drift and slot rates in a bounded family.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1900000

variable {L x y T Δ C K M b A₀ B₀ R X₀ : ℝ} {m : ℕ} {A Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ} {d : ListData m}
  {P : Type} [TopologicalSpace P] {B : Program P m}
  {l : VelocityInterpolation (interior A) K}
  {lift : H (interior A)}

def Observed (dom : Domain (interior A) Γ) (f : Frame L) (Y : Plane → Plane)
    (φ : Fin m → ℝ → ℝ) (lift : H (interior A)) (A₀ C M x : ℝ)
    (d : ListData m) (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Inputs (interior A) T) (ω : Scalar (interior A)) : Prop :=
  ∃ (Z : ℝ → Scalar (interior A)) (J : Load (interior A) T)
    (q : PhysicalData dom T (lag m) h A₀ C M (d.slots (n := n) x h hh) Z J),
    Z T = ω ∧ BodyWall q.F q.g a.F ∧ DriftLoad q.Y a.B ∧
    recover dom (Z 0) = a.x ∧ q.lift = lift ∧
    ∀ i, ForSlot f A Y (φ i.2) (d.slots x h hh i) (q.flow i)

private theorem represents_end {n : ℕ} {d : ListData m} {h : ℝ} {hh : 0 < h}
    {dom : Domain (interior A) Γ} {Z : ℝ → Scalar (interior A)}
    {G : Load (interior A) T} {u : V (interior A) T}
    {g : Fin n × Fin m → Scalar (interior A)} {flow : Fin n × Fin m → Flow}
    (c : LocalPath dom T (lag m) h A₀ C M (d.slots (n := n) x h hh) Z l G u)
    (he : g = fun i => c.P i (ends (d.slots x h hh) i)) (hf : c.flow = flow) :
    ∀ i, ⇑(g i) =ᵐ[volume.restrict (interior A)] flow i (ListData.ending x h i) := by
  subst g flow
  exact fun i => (c.packet i).represents _ ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩

open LocalPath

theorem uniform_correction (dom : Domain (interior A) Γ) (B : Program P m)
    (l : VelocityInterpolation (interior A) K) (hT : 0 ≤ T)
    (hx : 0 ≤ x) (hs : T-Δ ≤ x) (hy : y ≤ T)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (ha : 0 ≤ A₀) (hR : 0 ≤ R) (B₀ X₀ : ℝ) :
    ∃ D : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (hh : 0 < h) (n : ℕ), x+n*h = y →
      ∀ (k : P) (a : Inputs (interior A) T) (ω : Scalar (interior A)),
      Bounded a.B B₀ → (∀ u, ‖a.B u‖ ≤ R*‖u‖) → ‖a.x‖ ≤ X₀ → ‖a.F‖ ≤ X₀ →
      Observed dom f Y φ lift A₀ C M x (B.data k) n h hh a ω →
      Nonempty (Corrected dom f Y φ l lift Δ D x (B.data k) n h hh a ω) := by
  obtain ⟨D,_,hD⟩ := Flux.nonlinear dom C M hc hm
  let H₀ := largest B.base C M D
  have hC : C ≤ H₀ := le_max_left _ _
  have hh' := hc.trans hC
  have hM : M ≤ H₀ := le_max_of_le_right (le_max_left _ _)
  have hd : D ≤ H₀ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hg : max (B.base.G+1) B.base.coefficient ≤ H₀ :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hβ : 0 ≤ sampleFactor (lag m) A₀ := by
    have := lag_pos m
    unfold sampleFactor
    positivity
  have hu₀ := FixedMesh.varying dom hT (lag_pos m) hβ hh' Δ B₀ X₀ l hR
  let U := hu₀.choose
  have hu := hu₀.choose_spec.2
  refine ⟨U,?_⟩
  filter_upwards [hu,fine_grid B.base,fits_small (lag m) A₀ D H₀] with h hU hf hfit
  intro hh n hn k a ω hbound hop hinit hload ho
  let d := B.data k
  let p := d.slots (n := n) x h hh
  have he := hn.trans_le hy
  have hp : Packed T Δ p := d.packed hh hf hx hs he
  have hr (i : Fin n × Fin m) : (p i).r ≤ H₀*h := by
    rw [mul_comm H₀]
    exact (d.radius_bounds x hh hf.1 i).2.trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hg) hh.le)
  have hb (i : Fin n × Fin m) : (p i).bound ≤ H₀*h := by
    rw [mul_comm H₀]
    exact (d.slot_bound x _ hf.1 i).trans
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hg) hh.le)
  let W := ho.choose
  let q := ho.choose_spec.choose_spec.choose
  have hq₀ := ho.choose_spec.choose_spec.choose_spec
  have hw := hq₀.1
  have hf' := hq₀.2.1
  have hyr := hq₀.2.2.1
  have hx' := hq₀.2.2.2.1
  have hlift := hq₀.2.2.2.2.1
  have hflow := hq₀.2.2.2.2.2
  have he' := q.corrected l hf' hyr hc hm (mul_pos (lag_pos m) hh).le hp
    (fun i => (hr i).trans hfit.1)
  let u := he'.choose
  let c := he'.choose_spec.choose
  have hq := he'.choose_spec.choose_spec
  let Z := remainder p q.Q W
  have hstart : recover dom (Z 0) = a.x :=
    (congrArg (recover dom) (remainder_zero hp _ _)).trans hx'
  have hv := c.fixed (lag_le m) hc ha (D := D) hD hh' hM hd hC hfit hp
    (scheduled d hh hf hx he) hr hb
  let g := hv.choose
  have hg' := hv.choose_spec
  have haux := hU (Fin n × Fin m) p Z a.B a.F u g hbound hop ((congrArg norm hstart).trans_le hinit) hload
  let e := haux.2.2.choose
  have heq := haux.2.2.choose_spec
  have h₁ := heq.1
  refine ⟨⟨Z,(remainder_end hp _ _).trans hw,e,u,
    ⟨h₁.represents,h₁.initial.trans hstart,h₁.integrated⟩,haux.1,haux.2.1,
    heq.2.1.trans (hg'.1.trans (hq.1.trans hlift)),
    (heq.2.2.2.1.trans hg'.2.1).trans heq.2.2.1.symm,q.flow,hflow,?_⟩⟩
  exact represents_end c (heq.2.2.2.2.1.trans hg'.2.2) hq.2

end SingleControl.Pulse.Cartesian
