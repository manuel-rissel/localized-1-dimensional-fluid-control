module
public import SingleControl.HeightTopologyCriteria

/-! # A single unnormalized amplitude for a fixed combination -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open LocalizedBoundary MeasureTheory Planar.InletProof
open scoped InnerProductSpace

variable {φ q α : ℝ → ℝ} {ν T t b ζ m : ℝ} {x : H Ω} {F : ℝ → H Ω} {y : X Ω}

/-- The two coefficients coincide with the prescribed pair (t α, α) for all times.
The weak solution includes both physical Green formulas. -/
def combinedEnd (p : Densities c) (q φ : ℝ → ℝ) (t ν T : ℝ) (x : H Ω)
    (F : ℝ → H Ω) (α : ℝ → ℝ) (y : X Ω) : Prop :=
  ∃ s : Trajectory p q φ ν T F (fun τ => t * α τ) α, s.U 0 = x ∧ s.U T = val Ω y

/-- Both parts of the steering statement, with the original flux and original
trace and with the same small-primitive requirement on the single amplitude. -/
def combinedSteering (p : Densities c) (q φ : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) →
    ∀ k : ℕ, 1 ≤ k → ∀ L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k), ∀ v : X Ω,
    ∃ α, Wall.Admissible T b ζ α ∧ ∃ y, combinedEnd p q φ t ν T x F α y ∧
      ‖y-v‖ < ε ∧ L y = L v) ∧
  ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ R : ℝ, 0 < R → ∀ V : Set (X Ω), V.Nonempty → IsCompact V →
    ∀ B : Set (Reset.Drive Ω T), B.Nonempty → IsCompact B →
    ∃ α : V → ℝ → ℝ, Wall.Family V T b ζ α ∧ ∃ γ < ε,
      ∀ x ∈ Solenoidal Ω, ‖x‖ ≤ R → ∀ f ∈ B, ∀ F : ℝ → H Ω,
        ⇑f =ᵐ[volume.restrict (Ioo 0 T)] F →
        ∀ v : V, ∃ y : X Ω, combinedEnd p q φ t ν T x F (α v) y ∧ ‖y-v.val‖ ≤ γ

theorem scaled_admissible (hm : m ≠ 0) (h : Wall.Admissible T b (ζ * |m|) α) :
    Wall.Admissible T b ζ (fun τ => m⁻¹ * α τ) := by
  refine ⟨contDiff_const.mul h.smooth,h.compact.mul_left,
    (tsupport_mul_subset_right (f := fun _ => m⁻¹) (g := α)).trans h.support,?_,?_⟩
  · rw [intervalIntegral.integral_const_mul,h.zero,mul_zero]
  intro t ht
  rw [intervalIntegral.integral_const_mul,abs_mul,abs_inv,inv_mul_lt_iff₀ (abs_pos.mpr hm),mul_comm]
  exact h.small t ht

theorem scaled_family {K : Type} [TopologicalSpace K] {a : K → ℝ → ℝ}
    (hm : m ≠ 0) (h : Wall.Family K T b (ζ * |m|) a) :
    Wall.Family K T b ζ (fun i τ => m⁻¹ * a i τ) := by
  obtain ⟨J,hc,hi,hj⟩ := h.common
  refine ⟨fun i => scaled_admissible hm (h.valid i),⟨J,hc,hi,fun i =>
    (tsupport_mul_subset_right (f := fun _ => m⁻¹) (g := a i)).trans (hj i)⟩,?_⟩
  intro n
  simp_rw [iteratedDeriv_const_mul_field]
  exact continuous_const.mul (h.joint n)

theorem denormalize (hf : ∀ z, flux r z = (q z + t * flux p z)/m)
    (h : Wall.Ends r (fun z => φ z / m) ν T x F α y) :
    combinedEnd p q φ t ν T x F (fun τ => m⁻¹ * α τ) y := by
  obtain ⟨s,h₀,hT⟩ := h
  refine ⟨⟨s.U,s.u,s.vort,s.Dvort,s.continuous,s.energy,s.value,s.curl,s.curl_continuous,
    s.curl_energy,s.momentum,?_,?_⟩,h₀,hT⟩
  · intro τ hτ ψ hψ hk
    refine (s.normal τ hτ ψ hψ hk).trans ?_
    apply setIntegral_congr_fun (measurableSet_Ioo.union measurableSet_Ioo)
    intro z _
    change _ * (α τ * flux r z) = _ * (t * (m⁻¹ * α τ) * flux p z + (m⁻¹ * α τ) * q z)
    rw [hf]
    ring
  filter_upwards [s.vorticity] with τ hτ
  intro i ψ hψ hk
  refine (hτ i ψ hψ hk).trans ?_
  apply setIntegral_congr_fun (measurableSet_Ioo.union measurableSet_Ioo)
  intro z _
  ring

theorem combined_of_test (dom : Domain Ω Γ) (hm : m ≠ 0)
    (hf : ∀ z, flux r z = (q z + t * flux p z)/m) (hφ : Trace c φ)
    (ht : InletTest r (fun z => φ z / m)) : combinedSteering p q φ t := by
  have hφ' : Trace c (fun z => φ z / m) := ⟨hφ.smooth.div_const _,
    fun z hz => by simp only [hφ.off _ hz,zero_div]⟩
  have hs := (test_controls dom hφ' ht).2
  constructor
  · intro ν T b ε ζ hν hb hT hε hζ x hx F hF k hk L v
    obtain ⟨y,⟨α,ha,he⟩,hy,hL⟩ := hs.1 ν T b ε (ζ*|m|) hν hb hT hε
      (mul_pos hζ (abs_pos.mpr hm)) x hx F hF k hk L v
    exact ⟨_,scaled_admissible hm ha,y,denormalize hf he,hy,hL⟩
  intro ν T b ε ζ hν hb hT hε hζ R hR V hv hV B hb' hB
  obtain ⟨a,ha,γ,hγ,he⟩ := hs.2 ν T b ε (ζ*|m|) hν hb hT hε
    (mul_pos hζ (abs_pos.mpr hm)) R hR V hv hV B hb' hB
  refine ⟨_,scaled_family hm ha,γ,hγ,?_⟩
  intro x hx hr f hf' F hF v
  obtain ⟨y,hy,hy'⟩ := he x hx hr f hf' F hF v
  exact ⟨y,denormalize hf hy,hy'⟩

theorem fixed_combination_controls (dom : Domain Ω Γ) (hq : OnArcs c q) (hz : (∫ z, q z) = 0)
    (hm : StrictMonoOn (q / flux p) (Ioo 0 c.L) ∨ StrictAntiOn (q / flux p) (Ioo 0 c.L)) :
    (∀ φ, Trace c φ → φ ≠ 0 →
      {t : {t // Inlet.Admissible p q t} | ¬ combinedSteering p q φ t.val}.Subsingleton) ∧
    {t : {t // Inlet.Admissible p q t} |
      ∃ φ, Trace c φ ∧ φ ≠ 0 ∧ ¬ combinedSteering p q φ t.val}.Countable := by
  obtain ⟨m,P,hn,hf,ho,hc⟩ := Inlet.fixed_combination hq hz hm
  constructor
  · intro φ ht hne i hi j hj
    exact ho φ ht hne (x := i) (y := j) (fun h => hi (combined_of_test dom (hn i) (hf i) ht h))
      (fun h => hj (combined_of_test dom (hn j) (hf j) ht h))
  apply hc.mono
  rintro i ⟨φ,ht,hne,h⟩
  exact ⟨φ,ht,hne,fun h' => h (combined_of_test dom (hn i) (hf i) ht h')⟩

end SingleControl.HeightTopology
