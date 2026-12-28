module
public import SingleControl.ConeHeatFlat

/-! # Smoothness in time of the vorticity and its Dirichlet gradient -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {D : ℝ → Scalar Ω →L[ℝ] H Ω} {W : ℝ → H Ω}

private lemma from_prim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {u v : ℝ → E} (hT : 0 < T)
    (hv : Flat T n v) (he : EqOn u (prim v) (Icc 0 T)) : Flat T (n+1) u := by
  apply Flat.congr _ he hT
  exact ⟨⟨prim_cont hT.le hv.base.1.integrableOn_Icc,prim_zero _⟩,
    v,hv,fun _ ht => prim_deriv hv.base.1 ht⟩

theorem heat_flat (h : Domain Ω Γ) (hT : 0 < T) (hd : ContDiff ℝ ∞ D) {n : ℕ}
    (hw : Flat T n W) (p : HeatPath 1 T (0 : Scalar Ω) J)
    (hj : ∀ t ∈ Icc 0 T, J t = D t (p.z t) + W t) : Flat T n p.z := by
  induction n generalizing W J with
  | zero => exact ⟨p.continuous,p.initial⟩
  | succ n ih =>
    obtain ⟨W',hw',he⟩ := hw.2
    obtain ⟨hd₀,hd'⟩ := contDiff_infty_iff_deriv.mp hd
    obtain ⟨K,v,hk,hv,_⟩ := heat_derivative h hT hd.continuous.continuousOn
      hd'.continuous.continuousOn hw.base.1 hw'.base.1 hw.base.2
      (fun s _ => (hd₀ s).hasDerivAt) he p hj
    have hW : Flat T n (fun s => deriv D s (p.z s) + W' s) :=
      ((ih hw.lower p hj).apply hd').add hw'
    exact from_prim hT (ih hW v hk) hv

/-- Pointwise gradient chosen on the domain of the closed operator.
Any Dirichlet graph determines the same value. -/
def grad (x : Scalar Ω) : H Ω := by
  classical
  exact if h : ∃ G, DirichletGraph x G then h.choose else 0

theorem grad_eq {x : Scalar Ω} {G : H Ω} (h : DirichletGraph x G) : grad x = G := by
  have he : ∃ G, DirichletGraph x G := ⟨G,h⟩
  have hz := he.choose_spec.sub h
  rw [sub_self] at hz
  rw [grad,dite_eq_left he]
  exact sub_eq_zero.mp hz.zero_gradient

theorem grad_ae (p : HeatPath 1 T (0 : Scalar Ω) J) :
    (grad ∘ p.z) =ᵐ[volume.restrict (Icc 0 T)] p.G :=
  p.gradient.mono fun _ h => grad_eq h

private theorem grad_prim (v : HeatPath 1 T (0 : Scalar Ω) J) (ht : t ∈ Icc 0 T) :
    prim (grad ∘ v.z) t = prim v.G t := by
  rw [prim,prim,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) (grad_ae v))

theorem heat_step (h : Domain Ω Γ) (hT : 0 < T) (hd : ContDiff ℝ ∞ D)
    (hw : ∀ n, Flat T n W) (p : HeatPath 1 T (0 : Scalar Ω) J)
    (hj : ∀ t ∈ Icc 0 T, J t = D t (p.z t) + W t) :
    ∃ (F K : ℝ → H Ω) (v : HeatPath 1 T (0 : Scalar Ω) K),
      (∀ n, Flat T n F) ∧ (∀ t ∈ Icc 0 T, K t = D t (v.z t) + F t) ∧
      EqOn p.z (prim v.z) (Icc 0 T) ∧
      EqOn (grad ∘ p.z) (prim (grad ∘ v.z)) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, DirichletGraph (p.z t) (grad (p.z t))) := by
  obtain ⟨W',hw',he⟩ := flat_next hT hw
  obtain ⟨hd₀,hd'⟩ := contDiff_infty_iff_deriv.mp hd
  obtain ⟨K,v,hk,hv,hg⟩ := heat_derivative h hT hd.continuous.continuousOn
    hd'.continuous.continuousOn (hw 0).base.1 (hw' 0).base.1 (hw 0).base.2
    (fun s _ => (hd₀ s).hasDerivAt) he p hj
  refine ⟨fun s => deriv D s (p.z s) + W' s,K,v,?_,hk,hv,?_,?_⟩
  · exact fun n => ((heat_flat h hT hd (hw n) p hj).apply hd').add (hw' n)
  · exact fun t ht => (grad_eq (hg t ht)).trans (grad_prim v ht).symm
  · intro s hs
    rw [grad_eq (hg s hs)]
    exact hg s hs

theorem grad_flat (h : Domain Ω Γ) (hT : 0 < T) (hd : ContDiff ℝ ∞ D)
    (hw : ∀ n, Flat T n W) (p : HeatPath 1 T (0 : Scalar Ω) J)
    (hj : ∀ t ∈ Icc 0 T, J t = D t (p.z t) + W t) (n : ℕ) :
    Flat T n (grad ∘ p.z) := by
  induction n generalizing W J with
  | zero =>
    obtain ⟨_,_,v,_,_,_,hg,_⟩ := heat_step h hT hd hw p hj
    have hv : IntegrableOn (grad ∘ v.z) (Icc 0 T) :=
      (grad_int v).congr (grad_ae v).symm
    exact ⟨(prim_cont hT.le hv).congr hg,(hg (left_mem_Icc.mpr hT.le)).trans (prim_zero _)⟩
  | succ n ih =>
    obtain ⟨_,_,v,hf,hk,_,hg,_⟩ := heat_step h hT hd hw p hj
    exact from_prim hT (ih hf v hk) hg

end SingleControl.Cone.Passive
