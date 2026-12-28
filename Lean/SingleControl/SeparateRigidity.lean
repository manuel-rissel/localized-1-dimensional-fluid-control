module
public import SingleControl.SeparateResponses
public import SingleControl.SeparatePatch
public import SingleControl.SeparateHopfBand

/-! # Rigidity and separation in any positive regular band -/
@[expose] public noncomputable section
namespace SingleControl.Separate
open Set LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Inlet SingleControl.Inlet.Band SingleControl.Rigidity
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Set ℝ}
    {t a b d s : ℝ} (dom : Domain Ω Γ)

/-- One regular point supplies the disjoint tests. The trace identities
for these same two probes hold along the full translated interval. -/
theorem localTests (h : Parallel p (Y dom p) (V (I := I) dom p) a b d)
    (hs : s ∈ Ioo a b) (hr : deriv p.u s ≠ 0) (hi : I ∈ 𝓝 (p.u s))
    (R : Rigid) (hR : ∀ z ∈ Ioo a b, R.act (c.ξ z) = c.ξ (z+d) ∧
      R.linear ((inlet c).normal z) = (inlet c).normal (z+d)) :
    LocalTests p R := by
  obtain ⟨q,r,hd,_,_,_,hq,hr'⟩ := positive_pair dom p (h.inside hs) hr hi
  exact localTests_of_traces (g := q.lift dom p) (h := r.lift dom p) (ψ := normalStream dom p)
    dom h.interval h.inside h.shifted hR h.heights
    (q.lift_spec dom p).1 (r.lift_spec dom p).1 (normal_spec dom p).harmonic
    hq hr' (disjoint_wall dom p hd) (normal_spec dom p).derivative
    (fun _ hz => parallel_values h hz (level_values dom p) q)
    (fun _ hz => parallel_values h hz (level_values dom p) r)
    (fun _ hz => parallel_normal h hz q) (fun _ hz => parallel_normal h hz r)
    (fun _ hz => parallel_stream h hz)

/-- Exclude a nonzero translation using the actual measurements. Here
regularity concerns only the interval obtained from the inverse branches. -/
theorem no_parallel (h : Parallel p (Y dom p) (V (I := I) dom p) a b d)
    (hr : ∀ z ∈ Ioo a b, deriv p.u z ≠ 0)
    (hi : ∀ z ∈ Ioo a b, I ∈ 𝓝 (p.u z)) : False := by
  obtain ⟨R,hR⟩ := arc_rigidity c h.interval h.inside h.shifted
    (fun z hz => (responses dom h hz (hr z hz) (hi z hz)).eq.symm)
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr h.interval
  have hw := localTests dom h hz (hr z hz) (hi z hz) R hR
  have he := hw.fixed dom (h.inside hz) (h.shifted _ hz) (hR z hz).1
  exact h.nonzero (add_left_cancel (he.symm.trans (add_zero z).symm))

theorem Y_continuous (p : Densities c) : Continuous (Y dom p) :=
  tangentialY_continuous c (normalStream dom p).smooth

theorem V_continuous (p : Densities c) (k : Probe I) : Continuous (V dom p k) :=
  Probe.continuous c (S := streams dom p) (fun q => (q.lift dom p).smooth) k

/-- Purely spatial conclusion. Every candidate is a nonnegative level
probe or a physical bracket of two probes with disjoint height supports. -/
theorem positive_separation (B : Band p t) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ Ioo B.low B.high ∧
      ∃ L : Finset (Probe (Ioo B.low B.high)), ∀ i j,
        (EqOn (B.W i) (B.W j) (Ioo l r) ∨ ∀ s ∈ Ioo l r, B.W i s ≠ B.W j s) ∧
        ∀ s ∈ Ioo l r, B.Tied i j (Y dom p) (V dom p) L s → i = j := by
  apply separation_on_band B (Y_continuous dom p).continuousOn
    (fun k => (V_continuous dom p k).continuousOn)
  intro a b d h hm
  exact no_parallel dom h (fun z hz => B.regular _ (hm z hz) z rfl)
    (fun z hz => isOpen_Ioo.mem_nhds (hm z hz))

/-- The same result with supports restricted in advance. The labels
remain those of the original band even when its centre was discarded. -/
theorem positive_subband (B : Band p t) {u v : ℝ}
    (huv : u < v) (hi : Ioo u v ⊆ Ioo B.low B.high) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ Ioo u v ∧
      ∃ L : Finset (Probe (Ioo u v)), ∀ i j,
        (EqOn (B.W i) (B.W j) (Ioo l r) ∨ ∀ s ∈ Ioo l r, B.W i s ≠ B.W j s) ∧
        ∀ s ∈ Ioo l r, B.Tied i j (Y dom p) (V dom p) L s → i = j := by
  apply separation_on_subband B huv hi (Y_continuous dom p).continuousOn
    (fun k => (V_continuous dom p k).continuousOn)
  intro a b d h hm
  exact no_parallel dom h (fun z hz => B.regular _ (hi (hm z hz)) z rfl)
    (fun z hz => isOpen_Ioo.mem_nhds (hm z hz))

/-- Starting just with the physical domain and densities, choose an
attained band. Each retained height has at least two branches, and the
weight on every branch is nonzero. -/
theorem separating_band (p : Densities c) :
    ∃ (t : ℝ) (B : Band p t), Nontrivial (Fibre p t) ∧
      ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ Ioo B.low B.high ∧
        (∀ u ∈ Ioo l r, ∃ y ∈ Ioo 0 c.L, ∃ z ∈ Ioo 0 c.L, y ≠ z ∧ p.u y = u ∧ p.u z = u) ∧
        (∀ i, ∀ u ∈ Ioo l r, B.W i u ≠ 0) ∧
        ∃ L : Finset (Probe (Ioo B.low B.high)), ∀ i j,
          (EqOn (B.W i) (B.W j) (Ioo l r) ∨ ∀ s ∈ Ioo l r, B.W i s ≠ B.W j s) ∧
          ∀ s ∈ Ioo l r, B.Tied i j (Y dom p) (V dom p) L s → i = j := by
  obtain ⟨t,B,i,j,hij,hp⟩ := populated_band p
  obtain ⟨l,r,hlr,hi,L,h⟩ := positive_separation dom B
  refine ⟨t,B,⟨i,j,hij⟩,l,r,hlr,hi,?_,fun k u hu => B.weight_ne k (hi hu),L,h⟩
  intro u hu
  have hpos := B.positive.trans (hi hu).1
  have hei := B.right u (hi hu) i
  have hej := B.right u (hi hu) j
  exact ⟨_,positive_preimage p hpos hei,_,positive_preimage p hpos hej,
    (hp u (hi hu)).1,hei,hej⟩

end SingleControl.Separate
