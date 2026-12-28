module
public import SingleControl.ConeHeatTimeOrder
public import SingleControl.PulseWeakPoisson

/-! # Spatial regularity at every finite order for the passive flow -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {M : Scalar Ω →L[ℝ] H Ω} {α : ℝ → ℝ} {Z : ℝ → Scalar Ω}

open SingleControl.Pulse.Cartesian (potentialMap potential_weak)
variable {Y : Plane → Plane}

theorem poisson_operators (h : Domain Ω Γ) :
    ∃ B : Scalar Ω →L[ℝ] H Ω, ∀ z, WeakPoisson z (potentialMap h z) (B z) := by
  obtain ⟨B,_,hb⟩ := weak_poisson_compact h.isOpen h.bounded
  refine ⟨B,fun z => ?_⟩
  obtain ⟨_,hw⟩ := hb z
  obtain ⟨_,hp,_⟩ := potential_weak h z
  rw [(hp.unique h.isOpen h.bounded hw).1]
  exact hw

namespace SmoothPath
variable (p : SmoothPath T M α Z)

def load := p.v + α • (M.adjoint ∘ p.G) + Z

theorem load_smooth (ha : ContDiff ℝ ∞ α) (hz : ContDiffOn ℝ ∞ Z (Ioo 0 T)) :
    ContDiffOn ℝ ∞ p.load (Ioo 0 T) :=
  ((flat_infty p.flat_v).add (ha.contDiffOn.smul (contDiffOn_const.clm_apply
    (flat_infty p.flat_G)))).add hz

theorem poisson_time (h : Domain Ω Γ) (ha : ContDiff ℝ ∞ α)
    (hz : ContDiffOn ℝ ∞ Z (Ioo 0 T)) (n : ℕ) (ht : t ∈ Ioo 0 T) :
    WeakPoisson (iteratedDeriv n p.load t) (iteratedDeriv n p.u t) (iteratedDeriv n p.G t) := by
  obtain ⟨B,hb⟩ := poisson_operators h
  have hu : p.u =ᶠ[𝓝 t] potentialMap h ∘ p.load := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((p.poisson _ (Ioo_subset_Icc_self hs)).unique h.isOpen h.bounded (hb _)).1
  have hg : p.G =ᶠ[𝓝 t] B ∘ p.load := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((p.poisson _ (Ioo_subset_Icc_self hs)).unique h.isOpen h.bounded (hb _)).2
  have hc := p.load_smooth ha hz
  rw [hu.iteratedDeriv_eq n,hg.iteratedDeriv_eq n,linear_time _ hc n ht,linear_time _ hc n ht]
  exact hb _

theorem regular (h : Domain Ω Γ) (a : Field M Y) (ha : ContDiff ℝ ∞ α)
    (hz : ∀ k, TimeOrder Ω T k Z) (k : ℕ) : TimeOrder Ω T k p.load := by
  have hc := p.load_smooth ha (hz 0).smooth
  induction k with
  | zero => exact ⟨hc,fun _ _ _ => order_zero h _⟩
  | succ k ih =>
    have hP (n : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 T) :=
      p.poisson_time h ha (hz 0).smooth n hs
    have hu (n : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 T) :=
      (ih.order n s hs).elliptic h (hP n s hs)
    have hv : TimeOrder Ω T (k+1) p.v := by
      refine ⟨flat_infty p.flat_v,?_⟩
      intro n s hs
      have he : p.v =ᶠ[𝓝 s] deriv p.u := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using (p.time r hr).deriv.symm
      rw [he.iteratedDeriv_eq n,← iteratedDeriv_succ']
      exact (hu _ _ hs).lower (by omega)
    have hg : TimeOrder Ω T (k+1) (M.adjoint ∘ p.G) := by
      refine ⟨contDiffOn_const.clm_apply (flat_infty p.flat_G),?_⟩
      intro n s hs
      rw [linear_time _ (flat_infty p.flat_G) n hs]
      exact a.order h (Nat.succ_pos k) (hu n s hs) (hP n s hs).graph
    exact (hv.add (hg.scale h ha) h).add (hz _) h

theorem orders (h : Domain Ω Γ) (a : Field M Y) (ha : ContDiff ℝ ∞ α)
    (hz : ∀ k, TimeOrder Ω T k Z) (ht : t ∈ Ioo 0 T) :
    Spatial.AllOrders Ω (p.u t ∘ vectorEquiv.symm) := by
  intro k
  have hl : Order Ω k (p.load t) := by
    simpa only [iteratedDeriv_zero] using (p.regular h a ha hz k).order 0 t ht
  exact hl.elliptic h (p.poisson t (Ioo_subset_Icc_self ht))

end SmoothPath

end SingleControl.Cone.Passive
