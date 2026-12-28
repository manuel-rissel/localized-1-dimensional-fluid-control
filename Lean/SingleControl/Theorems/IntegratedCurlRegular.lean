module
public import SingleControl.Theorems.IntegratedCurlDelay
import Mathlib.Tactic.Positivity

/-! # Strong representatives for arbitrary initial times -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}

/-- Actual continuous H¹ velocity, with its Dirichlet curl gradient
in L². The valuation clause rules out a default strong representative. -/
def Regular (b T : ℝ) (U D : ℝ → H Ω) : Prop :=
  ContinuousOn (fun t => strongValue Ω (U t)) (Icc b T) ∧
  (∀ t ∈ Icc b T, val Ω (strongValue Ω (U t)) = U t) ∧
  MemLp D 2 (volume.restrict (Icc b T)) ∧
  ∀ᵐ t ∂volume.restrict (Icc b T), DirichletGraph (curl Ω (strongValue Ω (U t))) (D t)

theorem regular (dom : Domain Ω Γ) (p : PositiveCurl u b) :
    Regular b T u.U p.G := by
  obtain ⟨hc,h⟩ := continuous_strong p dom
  refine ⟨hc,fun t ht => (h t ht).1,p.dissipation,?_⟩
  filter_upwards [p.gradient,ae_restrict_mem measurableSet_Icc] with t hg ht
  rwa [(h t ht).2]

theorem Regular.shift {U D : ℝ → H Ω} (h : Regular (b-a) (T-a) U D) :
    Regular b T (fun t => U (t-a)) (fun t => D (t-a)) := by
  have hμ : MeasurePreserving (fun t => t-a) (volume.restrict (Icc b T))
      (volume.restrict (Icc (b-a) (T-a))) := by
    have he : (fun t => t-a) ⁻¹' Icc (b-a) (T-a) = Icc b T := by
      ext t
      simp only [mem_preimage,mem_Icc,sub_le_sub_iff_right]
    rw [← he]
    exact (measurePreserving_sub_right volume a).restrict_preimage measurableSet_Icc
  have hm : MapsTo (fun t => t-a) (Icc b T) (Icc (b-a) (T-a)) :=
    fun _ ht => ⟨sub_le_sub_right ht.1 _,sub_le_sub_right ht.2 _⟩
  exact ⟨h.1.comp (continuous_id.sub continuous_const).continuousOn hm,
    fun t ht => h.2.1 _ (hm ht),h.2.2.1.comp_measurePreserving hμ,
    hμ.quasiMeasurePreserving.ae h.2.2.2⟩

theorem Regular.difference {U V D A : ℝ → H Ω} (p : Regular b T U D) (q : Regular b T V A) :
    MemLp (D-A) 2 (volume.restrict (Icc b T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc b T),
      DirichletGraph (curl Ω (strongValue Ω (U t)-strongValue Ω (V t))) ((D-A) t) := by
  refine ⟨p.2.2.1.sub q.2.2.1,?_⟩
  filter_upwards [p.2.2.2,q.2.2.2] with t hp hq
  rw [map_sub]
  exact hp.sub hq

theorem Regular.unique_gradient {U D A : ℝ → H Ω}
    (p : Regular b T U D) (q : Regular b T U A) :
    D =ᵐ[volume.restrict (Icc b T)] A := by
  filter_upwards [p.2.2.2,q.2.2.2] with t hp hq
  have h := hp.sub hq
  rw [sub_self] at h
  exact sub_eq_zero.mp h.zero_gradient

theorem sup_shift (φ : ℝ → ℝ) (a b T : ℝ) :
    (⨆ t : Icc b T, φ (t.val-a)) = ⨆ t : Icc (b-a) (T-a), φ t.val := by
  let f : Icc b T → Icc (b-a) (T-a) :=
    fun t => ⟨t.val-a,sub_le_sub_right t.property.1 _,sub_le_sub_right t.property.2 _⟩
  have h : Function.Surjective f := by
    rintro ⟨t,ht,hT⟩
    refine ⟨⟨t+a,by linarith,by linarith⟩,Subtype.ext ?_⟩
    exact add_sub_cancel_right _ _
  exact h.iSup_comp (fun t => φ t.val)

theorem integral_shift (φ : ℝ → ℝ) (a : ℝ) (hb : b ≤ T) :
    (∫ t in Icc b T, φ (t-a)) = ∫ t in Icc (b-a) (T-a), φ t := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_comp_sub_right φ a,intervalIntegral.integral_of_le
      (sub_le_sub_right hb a),← integral_Icc_eq_integral_Ioc]

end SingleControl.Theorems.IntegratedCurl
