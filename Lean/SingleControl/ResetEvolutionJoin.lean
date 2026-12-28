module
public import SingleControl.ResetEvolutionMesh

/-! # Combining the strong vorticity estimates across mesh times -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}

theorem translate_measure (a d : ℝ) :
    MeasurePreserving (fun t => t-a)
      (volume.restrict (Ioo a (a+d))) (volume.restrict (Ioo 0 d)) := by
  have he : (fun t => t-a) ⁻¹' Ioo 0 d = Ioo a (a+d) := by
    ext t
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [← he]
  exact (measurePreserving_sub_right volume a).restrict_preimage measurableSet_Ioo

theorem stitch_integrable {X : Type} [NormedAddCommGroup X] {u v : ℝ → X}
    (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (hu : Integrable (fun t => ‖u t‖^2) (volume.restrict (Ioo 0 a)))
    (hv : Integrable (fun t => ‖v t‖^2) (volume.restrict (Ioo 0 δ))) :
    Integrable (fun t => ‖stitch a u v t‖^2) (volume.restrict (Ioo 0 (a+δ))) := by
  rw [Free.split_measure ha (le_add_of_nonneg_right hd),integrable_add_measure]
  constructor
  · exact hu.congr (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun t ht => by simp only [stitch_left _ _ ht.2.le]))
  · exact ((translate_measure a δ).integrable_comp_of_integrable hv).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => by
        simp only [Function.comp_apply,stitch_right _ _ ht.1]))

theorem stitch_cost {u v : ℝ → H Ω} (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (hu : Integrable (fun t => ‖u t‖^2) (volume.restrict (Ioo 0 a)))
    (hv : Integrable (fun t => ‖v t‖^2) (volume.restrict (Ioo 0 δ))) :
    cost (stitch a u v) 0 (a+δ) = cost u 0 a + cost v 0 δ := by
  have hi := stitch_integrable ha hd hu hv
  rw [Free.split_measure ha (le_add_of_nonneg_right hd),integrable_add_measure] at hi
  rw [cost,Free.split_measure ha (le_add_of_nonneg_right hd),integral_add_measure hi.1 hi.2]
  congr 1
  · exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun t ht => by simp only [stitch_left _ _ ht.2.le]))
  · have he := cost_shift (stitch a u v) a hd
    rw [add_zero] at he
    refine he.symm.trans ?_
    exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun t ht => by simp only [stitch_right _ _ (lt_add_of_pos_right a ht.1),add_sub_cancel_left]))

theorem Comparison.join {u : ℝ → Scalar Ω} {D W : ℝ → H Ω}
    (ha : 0 ≤ a) (hd : 0 ≤ δ) (h : Comparison e a z G V) (h' : Comparison e δ u D W) :
    Comparison e (a+δ) (stitch a z u) (stitch a G D) (stitch a V W) := by
  refine ⟨stitch_integrable ha hd h.value h'.value,stitch_integrable ha hd h.energy h'.energy,
    stitch_integrable ha hd h.deviation h'.deviation,?_,?_⟩
  · rw [Free.split_measure ha (le_add_of_nonneg_right hd),ae_add_measure_iff]
    constructor
    · filter_upwards [h.graph,ae_restrict_mem measurableSet_Ioo] with t hg ht
      rwa [stitch_left _ _ ht.2.le,stitch_left _ _ ht.2.le]
    · filter_upwards [(translate_measure a δ).quasiMeasurePreserving.ae h'.graph,
        ae_restrict_mem measurableSet_Ioo] with t hg ht
      rwa [stitch_right _ _ ht.1,stitch_right _ _ ht.1]
  · rw [Free.split_measure ha (le_add_of_nonneg_right hd),ae_add_measure_iff]
    constructor
    · filter_upwards [h.negative,ae_restrict_mem measurableSet_Ioo] with t hg ht
      rwa [stitch_left _ _ ht.2.le,stitch_left _ _ ht.2.le]
    · filter_upwards [(translate_measure a δ).quasiMeasurePreserving.ae h'.negative,
        ae_restrict_mem measurableSet_Ioo] with t hg ht
      rwa [stitch_right _ _ ht.1,stitch_right _ _ ht.1]

def Poisson (B : Scalar Ω →L[ℝ] H Ω) := ∀ w, ∃ ψ, WeakPoisson w ψ (B w)

theorem Step.compare (p : Step ν δ F q) (hB : Poisson B) {r : Scalar Ω}
    (hr : ∃ c : ℝ, r = c • e) :
    Comparison e δ p.path.z p.path.G (fun t => B (p.path.z t - r)) := by
  have sub : Ioo (0:ℝ) δ ⊆ Icc 0 δ := Ioo_subset_Icc_self
  have hc : ContinuousOn (fun t => B (p.path.z t - r)) (Icc 0 δ) :=
    B.continuous.comp_continuousOn (p.path.continuous.sub continuousOn_const)
  refine ⟨(p.path.continuous.norm.pow 2).integrableOn_Icc.mono_set sub,
    (p.path.dissipation.mono_measure (Measure.restrict_mono_set _ sub)).integrable_norm_pow
      (by norm_num),
    (hc.norm.pow 2).integrableOn_Icc.mono_set sub,
    ae_restrict_of_ae_restrict_of_subset sub p.path.gradient,?_⟩
  obtain ⟨c,rfl⟩ := hr
  exact Eventually.of_forall fun _ => ⟨c,hB _⟩

theorem Mesh.compare (h : Mesh ν δ F q e B b z G V) (hd : 0 < δ) (hB : Poisson B) :
    Comparison e b z G V := by
  induction h with
  | first p =>
    simpa only [sub_zero] using p.compare (e := e) hB (r := 0) ⟨0,(zero_smul ℝ e).symm⟩
  | next prior p ih =>
    exact ih.join (hd.le.trans (prior.length hd)) hd.le
      (p.compare hB ⟨_,p.initial hd⟩)

end SingleControl.Reset
