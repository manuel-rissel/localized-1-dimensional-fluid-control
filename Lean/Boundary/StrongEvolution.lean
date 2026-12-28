module
public import Boundary.EnstrophyLimit
public import Boundary.CurlRepresentative

/-!
# Strong free evolution for the given body force

The same Galerkin sequence gives a variational velocity and the
bounds on its vorticity. Uniqueness transfers the bounds to every
energy representative. Summing the scalar equations gives the
continuous vorticity path without a differentiability assumption on
the prescribed force.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem EnergyVelocity.agrees_modal {h : Domain Ω Γ} {m : DirichletModes Ω}
    {l : VelocityInterpolation Ω K} {x : H Ω} {F : ℝ → H Ω}
    (a : EnergyVelocity Ω ν T x F) (hν : 0 < ν) (hT : 0 ≤ T) (hf : MemLp F 2 τ)
    (w : Lp (X Ω) 2 τ) (hw : ModalVelocity h m l ν x (hf.toLp F) w) :
    a.w =ᵐ[τ] ⇑w := by
  have hd := ModalVelocity.rhs_memLp hf hw
  obtain ⟨z,hz,h0,hn,ha,he,_⟩ := h.continuous_velocity m x (a.datum hT) w
    (velocityRHS l ν F w) hd (Lp.memLp w) hT (ModalVelocity.equations hf hw)
  have eqn {K' : ℝ} (l' : VelocityInterpolation Ω K') (t : ℝ) (ht : t ∈ Icc 0 T)
      (v : X Ω) : ⟪val Ω v,z t⟫_ℝ = ⟪val Ω v,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, velocityRHS l' ν F w r v := by
    rw [velocityRHS_indep l' l]
    exact h.integrated_all_tests m x z _ ht hd (he t ht) v
  exact (a.unique ⟨z,w,hz,h0,hn,Lp.memLp w,ha,eqn⟩ h hν hf).2

set_option maxHeartbeats 1200000 in
theorem Domain.strong_evolution (h : Domain Ω Γ) (hν : 0 < ν) :
    StrongEvolution Ω ν := by
  intro T hT x F hf a
  obtain ⟨m⟩ := dirichlet_modes h.isOpen h.bounded
  have : Countable m.ι := m.countable
  obtain ⟨s,_,hs⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset m.ι)
  obtain ⟨K,l,u,w,hu,_,hw,σ,_,hv⟩ := h.forced_modes m s hs hT.le hν (val Ω x) (hf.toLp F)
  obtain ⟨hb,G,hG,hg⟩ := h.enstrophy_limit m l hν hT.le x (hf.toLp F) s u w hu σ hv
  have ha := a.agrees_modal hν hT.le hf w hw
  have hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), DirichletGraph (curl Ω (a.w t)) (G t) := by
    filter_upwards [ha,hg] with t he ht
    rwa [he]
  refine a.curl_path h m hT.le G hG hd ?_
  have hc := hw.2.choose
  have hi := curlFlux_memLp l ν (Lp.memLp w) hf hG hg hb hc
  apply hi.ae_eq
  filter_upwards [ha] with t he
  simp only [he]

end LocalizedBoundary
