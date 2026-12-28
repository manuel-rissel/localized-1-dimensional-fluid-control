module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicStationarity
public import FlowAnalysis.ViscousProfiles

@[expose] public section

/-!
# Physical planar identities for the global background

Every differential operator below uses actual Frechet derivatives. The
gradient is the existing physical planar gradient; the curl convention is
partial_1 U_2 - partial_2 U_1 and J(x,y)=(-y,x). Mixed partials are proved
equal from smoothness. These identities identify the localized Euler and
viscous representatives before any quotient or projection is applied.
-/

noncomputable section

namespace FlowAnalysis.GlobalVectorCalculus

open Set PhysicalStress Periodization PeriodicStationarity ViscousProfiles Concentration

abbrev Plane := ℝ × ℝ

def planarCurl (u : Plane → Plane) (p : Plane) : ℝ :=
  directional (fun q => (u q).2) (1, 0) p - directional (fun q => (u q).1) (0, 1) p

def quarterTurn (p : Plane) : Plane := (-p.2, p.1)

/-- The Euclidean kinetic energy, written in coordinates because Plane
itself carries the product norm in the underlying formalization. -/
def kineticEnergy (u : Plane → Plane) (p : Plane) : ℝ :=
  (1 / 2 : ℝ) * ((u p).1 * (u p).1 + (u p).2 * (u p).2)

theorem directional_sub {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (d : Plane) :
    directional (fun q => f q - g q) d p = directional f d p - directional g d p := by
  simp only [directional, fderiv_fun_sub hf hg, sub_apply]

theorem directional_commute {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (a b p : Plane) :
    directional (directional f b) a p = directional (directional f a) b p := by
  have h₂ : ContDiffAt ℝ 2 f p := (contDiff_infty.mp hf 2).contDiffAt
  have hD := (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hs := h₂.isSymmSndFDerivAt (by norm_num) a b
  change fderiv ℝ (fun q => fderiv ℝ f q b) p a =
    fderiv ℝ (fun q => fderiv ℝ f q a) p b
  simpa only [fderiv_clm_apply hD (differentiableAt_const a),
    fderiv_clm_apply hD (differentiableAt_const b), add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, zero_apply, map_zero, zero_add] using hs

theorem planarCurl_contDiff {u : Plane → Plane} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (planarCurl u) :=
  (directional_contDiff hu.snd (1, 0)).sub (directional_contDiff hu.fst (0, 1))

theorem divergence_contDiff {u : Plane → Plane} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (divergence u) :=
  (directional_contDiff hu.fst (1, 0)).add (directional_contDiff hu.snd (0, 1))

theorem planarCurl_periodic {u : Plane → Plane} {L : ℝ}
    (hp : ∀ p n, u (p + shift L n) = u p) (p : Plane) (n : Lattice) :
    planarCurl u (p + shift L n) = planarCurl u p := by
  unfold planarCurl
  rw [directional_shift (f := fun q => (u q).2) (L := L)
      (fun p n => congrArg Prod.snd (hp p n)),
    directional_shift (f := fun q => (u q).1) (L := L)
      (fun p n => congrArg Prod.fst (hp p n))]

theorem divergence_periodic {u : Plane → Plane} {L : ℝ}
    (hp : ∀ p n, u (p + shift L n) = u p) (p : Plane) (n : Lattice) :
    divergence u (p + shift L n) = divergence u p := by
  unfold divergence
  rw [directional_shift (f := fun q => (u q).1) (L := L)
      (fun p n => congrArg Prod.fst (hp p n)),
    directional_shift (f := fun q => (u q).2) (L := L)
      (fun p n => congrArg Prod.snd (hp p n))]

theorem planarCurl_add {u v : Plane → Plane} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (p : Plane) :
    planarCurl (fun q => u q + v q) p = planarCurl u p + planarCurl v p := by
  simp only [planarCurl, Prod.fst_add, Prod.snd_add,
    directional_add (hu.differentiable (by simp) p).fst
      (hv.differentiable (by simp) p).fst,
    directional_add (hu.differentiable (by simp) p).snd
      (hv.differentiable (by simp) p).snd]
  ring

theorem planarCurl_gradient {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (p : Plane) : planarCurl (planarGradient f) p = 0 := by
  change directional (directional f (0, 1)) (1, 0) p -
    directional (directional f (1, 0)) (0, 1) p = 0
  rw [directional_commute hf]
  exact sub_self _

theorem planarCurl_eq_of_gradient_decomposition {U H : Plane → Plane} {γ : Plane → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hdecomp : U = fun p => H p + planarGradient γ p) : planarCurl U = planarCurl H := by
  funext p
  rw [hdecomp, planarCurl_add hH (planarGradient_contDiff hγ), planarCurl_gradient hγ,
    add_zero]

theorem kineticEnergy_contDiff {u : Plane → Plane} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (kineticEnergy u) :=
  contDiff_const.mul ((hu.fst.mul hu.fst).add (hu.snd.mul hu.snd))

theorem kineticEnergy_periodic {u : Plane → Plane} {L : ℝ}
    (hp : ∀ p n, u (p + shift L n) = u p) (p : Plane) (n : Lattice) :
    kineticEnergy u (p + shift L n) = kineticEnergy u p := by
  simp only [kineticEnergy, hp]

theorem directional_kineticEnergy {u : Plane → Plane} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (d : Plane) :
    directional (kineticEnergy u) d p =
      (u p).1 * directional (fun q => (u q).1) d p +
      (u p).2 * directional (fun q => (u q).2) d p := by
  have he := (((hu.fst.hasFDerivAt.mul hu.fst.hasFDerivAt).add
    (hu.snd.hasFDerivAt.mul hu.snd.hasFDerivAt)).const_mul (1 / 2 : ℝ)).fderiv
  dsimp only [Pi.mul_apply, Pi.add_apply] at he
  change fderiv ℝ (fun q => (1 / 2 : ℝ) *
    ((u q).1 * (u q).1 + (u q).2 * (u q).2)) p d = _
  rw [he]
  simp only [add_apply, smul_apply, smul_eq_mul,
    directional]
  ring

/-- The actual two-dimensional convection-gradient-curl identity. -/
theorem transport_self_eq_gradient_curl {u : Plane → Plane} {p : Plane}
    (hu : DifferentiableAt ℝ u p) :
    transport u u p = planarGradient (kineticEnergy u) p + planarCurl u p • quarterTurn (u p) := by
  apply Prod.ext
  · rw [transport_first hu]
    change _ = directional (kineticEnergy u) (1, 0) p + planarCurl u p * (-(u p).2)
    rw [directional_kineticEnergy hu]
    unfold planarCurl
    ring
  · rw [transport_second hu]
    change _ = directional (kineticEnergy u) (0, 1) p + planarCurl u p * (u p).1
    rw [directional_kineticEnergy hu]
    unfold planarCurl
    ring

theorem planarGradient_tsupport_subset (f : Plane → ℝ) :
    tsupport (planarGradient f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro p hp
  by_contra hn
  have hz := fderiv_of_notMem_tsupport ℝ hn
  exact hp (by simp only [planarGradient, hz, zero_apply]; rfl)

theorem planarCurl_tsupport_subset (u : Plane → Plane) :
    tsupport (planarCurl u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  intro p hp
  by_contra hn
  have h₁ := fderiv_of_notMem_tsupport ℝ (fun h => hn (tsupport_first_subset u h))
  have h₂ := fderiv_of_notMem_tsupport ℝ (fun h => hn (tsupport_second_subset u h))
  exact hp (by simp only [planarCurl, directional, h₁, h₂, zero_apply,
    sub_self])

theorem divergence_tsupport_subset (u : Plane → Plane) :
    tsupport (divergence u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  intro p hp
  by_contra hn
  have h₁ := fderiv_of_notMem_tsupport ℝ (fun h => hn (tsupport_first_subset u h))
  have h₂ := fderiv_of_notMem_tsupport ℝ (fun h => hn (tsupport_second_subset u h))
  exact hp (by simp only [divergence, directional, h₁, h₂, zero_apply,
    add_zero])

/-- A second-order local identity; no inverse Laplacian or third
derivative of a potential is used to establish it. -/
theorem negativeLaplacian_add_gradient_divergence {u : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (p : Plane) :
    negativeLaplacian u p + planarGradient (divergence u) p =
      -quarterTurn (planarGradient (planarCurl u) p) := by
  have h₁ := directional_contDiff hu.fst (1, 0)
  have h₂ := directional_contDiff hu.snd (0, 1)
  have hc₁ := directional_contDiff hu.snd (1, 0)
  have hc₂ := directional_contDiff hu.fst (0, 1)
  apply Prod.ext
  · change -(directional (directional (fun q => (u q).1) (1, 0)) (1, 0) p +
        directional (directional (fun q => (u q).1) (0, 1)) (0, 1) p) +
        directional (fun q => directional (fun q => (u q).1) (1, 0) q +
          directional (fun q => (u q).2) (0, 1) q) (1, 0) p =
        -(-directional (fun q => directional (fun q => (u q).2) (1, 0) q -
          directional (fun q => (u q).1) (0, 1) q) (0, 1) p)
    rw [directional_add (h₁.differentiable (by simp) p) (h₂.differentiable (by simp) p),
      directional_sub (hc₁.differentiable (by simp) p) (hc₂.differentiable (by simp) p),
      directional_commute hu.snd (1, 0) (0, 1) p]
    ring
  · change -(directional (directional (fun q => (u q).2) (1, 0)) (1, 0) p +
        directional (directional (fun q => (u q).2) (0, 1)) (0, 1) p) +
        directional (fun q => directional (fun q => (u q).1) (1, 0) q +
          directional (fun q => (u q).2) (0, 1) q) (0, 1) p =
        -directional (fun q => directional (fun q => (u q).2) (1, 0) q -
          directional (fun q => (u q).1) (0, 1) q) (1, 0) p
    rw [directional_add (h₁.differentiable (by simp) p) (h₂.differentiable (by simp) p),
      directional_sub (hc₁.differentiable (by simp) p) (hc₂.differentiable (by simp) p),
      directional_commute hu.fst (0, 1) (1, 0) p]
    ring

/-- The actual viscous field is localized in the support of H when U
has the Helmholtz decomposition and zero physical divergence. -/
theorem negativeLaplacian_eq_local_representative {U H : Plane → Plane} {γ : Plane → ℝ}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hdiv : ∀ p, divergence U p = 0)
    (hdecomp : U = fun p => H p + planarGradient γ p) :
    negativeLaplacian U = fun p => negativeLaplacian H p + planarGradient (divergence H) p := by
  have hc := planarCurl_eq_of_gradient_decomposition hH hγ hdecomp
  have hd : divergence U = fun _ => 0 := funext hdiv
  funext p
  have h := negativeLaplacian_add_gradient_divergence hU p
  rw [hd, hc] at h
  have hz : planarGradient (fun _ : Plane => (0 : ℝ)) p = 0 := by
    simp only [planarGradient, fderiv_const_apply, zero_apply]
    rfl
  rw [hz, add_zero] at h
  exact h.trans (negativeLaplacian_add_gradient_divergence hH p).symm

theorem negativeLaplacian_tsupport_subset_of_decomposition
    {U H : Plane → Plane} {γ : Plane → ℝ}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hdiv : ∀ p, divergence U p = 0)
    (hdecomp : U = fun p => H p + planarGradient γ p) :
    tsupport (negativeLaplacian U) ⊆ tsupport H := by
  rw [negativeLaplacian_eq_local_representative hU hH hγ hdiv hdecomp]
  exact (tsupport_add _ _).trans (union_subset (negativeLaplacian_tsupport_subset H)
    ((planarGradient_tsupport_subset (divergence H)).trans (divergence_tsupport_subset H)))

end FlowAnalysis.GlobalVectorCalculus
