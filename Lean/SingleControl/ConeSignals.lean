module
public import SingleControl.ConeSample

/-! # Scalar controls for sampled families of pulse directions -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Topology SingleControl.Pulse LocalizedBoundary
open scoped ENNReal
set_option maxHeartbeats 720000

variable {K : Type} [TopologicalSpace K] {m : ℕ}
  {T Δ x width ε : ℝ} {a : K → ℝ → ℝ} {J : Set ℝ}

/-- A general background need not have zero integral. The same inner
compact support and smooth dependence are used throughout a family. -/
structure Background (T Δ : ℝ) (J : Set ℝ) (a : K → ℝ → ℝ) : Prop where
  valid : ∀ p, Control T Δ (a p)
  compact : IsCompact J
  inner : J ⊆ Ioo (T-Δ) T
  common : ∀ p, tsupport (a p) ⊆ J
  joint : ∀ k, Continuous (fun z : K × ℝ => iteratedDeriv k (a z.1) z.2)

/-- A single mesh size works over the entire parameter set. All pulses
fit inside the same compact interval. The background integral is preserved
exactly, and the primitive error tends to zero uniformly. -/
theorem signals (P : Program K m) (ha : Background T Δ J a)
    (hw : 0 < width) (hx : 0 ≤ x) (hx' : T-Δ < x) (hy : x+width < T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ hh : 0 < width/(n:ℝ),
      let f := fun p => a p + P.signals n x (width/n) hh p
      Background T Δ (J ∪ Icc x (x+width)) f ∧
      (∀ p, primitive (f p) T = primitive (a p) T) ∧
      ∀ p t, |primitive (f p) t - primitive (a p) t| < ε := by
  have ht : Tendsto (fun n : ℕ => width/n * P.base.coefficient) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop width).mul_const P.base.coefficient
  filter_upwards [eventually_gt_atTop 0, P.base.eventually_fine width,
    ht.eventually (gt_mem_nhds hε)] with n hn hf hb
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hh := div_pos hw hp
  have he : x + n * (width/n) = x + width := by rw [mul_div_cancel₀ _ hp.ne']
  let S (p : K) := (P.data p).slots (n := n) x (width/n) hh
  have hs (p) : Packed T Δ (S p) :=
    (P.data p).packed hh hf hx hx'.le (he.trans_le hy.le)
  have hs' (p) : Packed (x+width) width (S p) :=
    (P.data p).packed hh hf hx (by linarith) he.le
  refine ⟨hh,⟨fun p => ((hs p).background (ha.valid p)).1,ha.compact.union isCompact_Icc,
    union_subset ha.inner (fun _ h => ⟨hx'.trans_le h.1,h.2.trans_lt hy⟩),?_,?_⟩,
    fun p => ((hs p).background (ha.valid p)).2,?_⟩
  · intro p
    have h := (hs' p).control.support
    rw [add_sub_cancel_right] at h
    exact (tsupport_add _ _).trans
      (union_subset_union (ha.common p) (h.trans Ioo_subset_Icc_self))
  · intro k
    apply ((ha.joint k).add (P.signals_continuous n x hh k)).congr
    rintro ⟨p,t⟩
    have h₁ : ContDiff ℝ k (a p) := (ha.valid p).smooth.of_le (by simp)
    have h₂ : ContDiff ℝ k (P.signals n x (width/n) hh p) :=
      (hs p).control.smooth.of_le (by simp)
    exact (iteratedDeriv_add (h₁.contDiffAt (x := t)) h₂.contDiffAt).symm
  · exact fun p t => ((hs p).perturbation (ha.valid p) (mul_nonneg hh.le P.base.coeff_nonneg)
      ((P.data p).slot_bound x hh hf.1) t).trans_lt hb

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q w : α → ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν] [CompactSpace K] [T2Space K]

/-- Approximate any compact family of time-dependent directions with
one list and its physical scalar signals. The first error estimate is
for the smooth sum. The second uses the actual pulse widths, sampled
at their slot ends with the positive floor. Neither estimate is a
comparison of nonlinear Navier–Stokes endpoints. -/
theorem sampled_controls {D : K → Lp (Lp ℝ 2 μ) 2 ν} (hc : Continuous D)
    (hd : ∀ p, ∀ᵐ t ∂ν, D p t ∈ (boundary μ q w).carrier)
    (ht : ∀ᵐ t ∂ν, t ∈ Ioo x (x+width)) (ha : Background T Δ J a)
    (hw : 0 < width) (hx : 0 ≤ x) (hx' : T-Δ < x) (hy : x+width < T) (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Program K m) (u : Fin m → Lp ℝ 2 μ)
      (B : Set ℝ) (V : K → Lp (Lp ℝ 2 μ) 2 ν),
      (∀ j, 0 < P.base.A j) ∧
      (∀ j, ⇑(u j) =ᵐ[μ] fun y => P.base.A j * w y * (P.base.valid j).M (P.base.A j * q y)) ∧
      IsCompact B ∧ B ⊆ Ioo x (x+width) ∧
      (∀ p j, ContDiff ℝ (⊤ : ℕ∞) (P.g p j)) ∧ (∀ p j, tsupport (P.g p j) ⊆ B) ∧
      (∀ j k, Continuous (fun z : K × ℝ => iteratedDeriv k (P.g z.1 j) z.2)) ∧
      Continuous V ∧ (∀ p, ‖D p - V p‖ < ε) ∧
      (∀ p, ⇑(V p) =ᵐ[ν] fun t => ∑ j, P.g p j t • u j) ∧
      ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∃ hh : 0 < width/(n:ℝ),
        let f := fun p => a p + P.signals n x (width/n) hh p
        Background T Δ (J ∪ Icc x (x+width)) f ∧
        (∀ p, primitive (f p) T = primitive (a p) T) ∧
        (∀ p t, |primitive (f p) t - primitive (a p) t| < η) ∧
        Continuous (Sampling.sampled ν P u x width n) ∧
        ∀ p, ‖D p - Sampling.sampled ν P u x width n p‖ < ε := by
  obtain ⟨m,P,u,B,V,hA,hu,hB,hb,hs,hs',hj,hV,he,hv⟩ :=
    program hc hd isOpen_Ioo ht (half_pos hε)
  refine ⟨m,P,u,B,V,hA,hu,hB,hb,hs,hs',hj,hV,
    fun p => (he p).trans (half_lt_self hε),hv,?_⟩
  intro η hη
  have hg (j) : Continuous (fun z : K × ℝ => P.g z.1 j z.2) := by simpa using hj j 0
  filter_upwards [signals P ha hw hx hx' hy hη,
    Sampling.sampled_uniform P u hg hv ht hw (half_pos hε)] with n hn hn'
  obtain ⟨hh,hf,hi,hprim⟩ := hn
  refine ⟨hh,hf,hi,hprim,Sampling.sampled_continuous _ _ _ _ _ _,?_⟩
  intro p
  exact (norm_sub_le_norm_sub_add_norm_sub _ (V p) _).trans_lt
    ((add_lt_add (he p) (hn' p)).trans_eq (add_halves _))

end SingleControl.Cone
