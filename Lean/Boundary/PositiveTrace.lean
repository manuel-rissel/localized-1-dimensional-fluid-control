module

public import Boundary.TerminalValue
public import Boundary.CurlTrace

/-!
# The homogeneous vorticity trace for positive times

Each restart supplies a gradient on the remaining interval. Uniqueness
in the Dirichlet graph identifies these gradients with a single choice
depending only on the current vorticity. A countable exhaustion then
gives the trace almost everywhere, with local square integrability away
from the initial time.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter

variable {Ω Γ : Set Plane} {ν T : ℝ} {x : H Ω} {F : ℝ → H Ω}

private def graphGradient (z : Scalar Ω) : H Ω :=
  open Classical in
  if h : ∃ G : H Ω, DirichletGraph z G then h.choose else 0

omit spatialPair in
private theorem graphGradient_eq {z : Scalar Ω} {G : H Ω} (hg : DirichletGraph z G) :
    graphGradient z = G := by
  have h : ∃ G : H Ω, DirichletGraph z G := ⟨G,hg⟩
  rw [graphGradient,dite_eq_left h]
  have hd := h.choose_spec.sub hg
  rw [sub_self] at hd
  exact sub_eq_zero.mp hd.zero_gradient

theorem EnergyVelocity.strong_trace (a : EnergyVelocity Ω ν T x F) (h : Domain Ω Γ)
    (he : StrongEvolution Ω ν) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (c : Chart Ω Γ) :
    ∃ D : Fin 2 → ℝ → Scalar Ω,
      (∀ s : ℝ, 0 < s → ∀ i, MemLp (D i) 2 (volume.restrict (Ioo s T))) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        VorticityTrace c 0 (curl Ω (strongValue Ω (a.U t))) (fun i => D i t) := by
  let z := fun t => curl Ω (strongValue Ω (a.U t))
  let G := fun t => graphGradient (z t)
  have local_graph (s : ℝ) (hs : 0 < s) :
      MemLp G 2 (volume.restrict (Ioo s T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo s T), DirichletGraph (z t) (G t) := by
    by_cases hsT : s < T
    · obtain ⟨p⟩ := a.positive h he hf (show s ∈ Ioc 0 T from ⟨hs,hsT.le⟩)
      have hg : ∀ᵐ t ∂volume.restrict (Icc s T), DirichletGraph (z t) (p.G t) := by
        filter_upwards [p.gradient,ae_restrict_mem measurableSet_Icc] with t ht ht'
        unfold z
        rw [p.value t ht' _ (val_strongValue (p.strong t ht'))]
        exact ht
      constructor
      · refine (p.dissipation.ae_eq (g := G) ?_).mono_measure
          (Measure.restrict_mono_set _ Ioo_subset_Icc_self)
        exact hg.mono fun _ ht => (graphGradient_eq ht).symm
      · apply ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        filter_upwards [hg] with t ht
        rwa [show G t = p.G t from graphGradient_eq ht]
    · simp [Ioo_eq_empty hsT]
  refine ⟨fun i t => component Ω i (G t),
    fun s hs i => (local_graph s hs).1.continuousLinearMap_comp (component Ω i),?_⟩
  have hstep (n : ℕ) : ∀ᵐ t : ℝ, t ∈ Ioo (1 / (n + 1 : ℝ)) T →
      DirichletGraph (z t) (G t) :=
    (ae_restrict_iff' measurableSet_Ioo).mp (local_graph _ (by positivity)).2
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr hstep] with t ht
  intro ht'
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ht'.1
  exact (ht n ⟨hn,ht'.2⟩).vorticityTrace c

end LocalizedBoundary
