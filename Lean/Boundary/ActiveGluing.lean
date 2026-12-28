module

public import Boundary.Gluing
public import Boundary.Jet

/-!
# Switching on the controls after an initial free interval

The controls vanish through time b. The active segment starts from
the final velocity of the free motion. Uniqueness of the weak spatial
derivatives gives agreement of the two curls there. The temporal
boundary terms in the momentum equation then cancel under splicing.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.Free
open Set Filter MeasureTheory Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {ν b T : ℝ}
  {F : ℝ → H Ω} {α β : ℝ → ℝ} {z : X Ω}

/-- A controlled trajectory on the physical interval [b,T] starting
from a strong field. The momentum tests have support inside (b,T). -/
structure ActiveSegment (c : Chart Ω Γ) (ν b T : ℝ) (F : ℝ → H Ω) (z : X Ω)
    (α β : ℝ → ℝ) where
  U : ℝ → H Ω
  u : ℝ → H1 Ω
  ω : ℝ → Scalar Ω
  Dω : Fin 2 → ℝ → Scalar Ω
  initial : U b = val Ω z
  initial_curl : ω b = curl Ω z
  continuous : ContinuousOn U (Icc b T)
  energy : MemLp u 2 (volume.restrict (Ioo b T))
  value : ∀ t ∈ Ioc b T, (u t).val 0 = U t
  curl : ∀ t ∈ Ioc b T, IsCurl (u t) (ω t)
  curl_continuous : ContinuousOn ω (Icc b T)
  curl_energy : ∀ i, MemLp (Dω i) 2 (volume.restrict (Ioo b T))
  normal : ∀ t ∈ Icc b T, NormalTrace c (α t) (β t) (U t)
  vorticity : ∀ᵐ t ∂volume.restrict (Ioo b T),
    VorticityTrace c (β t) (ω t) (fun i => Dω i t)
  momentum : ∀ φ : Plane → Vec, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ x, divergence φ x = 0) →
    ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ioo b T →
      (∫ t in Ioo b T, ∫ x in Ω, residual ν (U t) (u t) (F t) φ χ t x) = 0

namespace ActiveSegment
variable (r : ActiveSegment c ν b T F z α β)

theorem initialFormula (hbT : b < T)
    (hF : MemLp F 2 (volume.restrict (Icc b T))) : ∀ φ : Plane → Vec, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ x, divergence φ x = 0) →
    ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ioo 0 T →
      Tested (Ω := Ω) (Ioo b T) (fun t => residual ν (r.U t) (r.u t) (F t) φ χ t)
        (χ b * ∫ x in Ω, ⟪r.U b x, φ x⟫_ℝ) := by
  intro φ hφ hk hs hd χ hχ hk' hs'
  have hpair := residual_pairable (ν := ν) r.continuous r.energy hF hφ hk hχ
  have hx := Filter.Eventually.of_forall (f := ae (volume.restrict (Ioo b T))) hpair.1
  have ht := hpair.2.mono_set Ioo_subset_Icc_self
  have hf : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hk
  let q := fun t => χ t * ∫ x in Ω, ⟪r.U t x, φ x⟫_ℝ
  have hq : ContinuousOn q (Icc b T) := by
    simp only [q,(velocity_pairing hf _).2]
    exact hχ.continuous.continuousOn.mul (r.continuous.inner continuousOn_const)
  refine ⟨hx,ht,initial_trace hbT hpair.2 hq ?_⟩
  intro δ hδ
  have hc := initialCutoff_smooth b T δ
  have hm := r.momentum φ hφ hk hs hd (χ * initialCutoff b T δ) (hχ.mul hc) hk'.mul_right
    (initialCutoff_support hδ hs')
  exact multiply_test hf hχ hc hpair.1 hm

private theorem joined_momentum {s : Solution c ν b F (fun _ => 0) (fun _ => 0)}
    (h : TerminalFormula T s) (hb : 0 ≤ b) (hbT : b < T)
    (hF : MemLp F 2 (volume.restrict (Icc b T)))
    (hU : s.U b = r.U b) :
    Momentum ν T (splice b s.U r.U) (splice b s.u r.u) F := by
  intro φ hφ hk hs hd χ hχ hk' hs'
  have hr := r.initialFormula hbT hF φ hφ hk hs hd χ hχ hk' hs'
  rw [← hU] at hr
  apply Tested.join (Ω := Ω) (h φ hφ hk hs hd χ hχ hk' hs') hr hb hbT.le
  · intro t ht
    simp only [splice_left ht.2.le]
  · intro t ht
    simp only [splice_right ht.1]

private theorem joined_vorticity (s : Solution c ν b F (fun _ => 0) (fun _ => 0))
    (hb : 0 ≤ b) (hbT : b ≤ T) (hβ : ∀ t ≤ b, β t = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), VorticityTrace c (β t)
      (splice b s.ω r.ω t) (fun i => splice b (s.Dω i) (r.Dω i) t) := by
  rw [split_measure hb hbT, ae_add_measure_iff]
  constructor
  · filter_upwards [s.vorticity,ae_restrict_mem measurableSet_Ioo] with t ht hm
    simpa only [splice_left hm.2.le,hβ t hm.2.le] using ht
  · filter_upwards [r.vorticity,ae_restrict_mem measurableSet_Ioo] with t ht hm
    simpa only [splice_right hm.1] using ht

private def joined (s : Solution c ν b F (fun _ => 0) (fun _ => 0))
    (h : TerminalFormula T s) (hb : 0 ≤ b) (hbT : b < T)
    (hF : MemLp F 2 (volume.restrict (Icc b T)))
    (hα : ∀ t ≤ b, α t = 0) (hβ : ∀ t ≤ b, β t = 0)
    (hU : s.U b = r.U b) (hω : s.ω b = r.ω b) :
    Solution c ν T F α β where
  U := splice b s.U r.U
  u := splice b s.u r.u
  ω := splice b s.ω r.ω
  Dω i := splice b (s.Dω i) (r.Dω i)
  continuous := splice_continuous (s.continuous.mono (fun _ ht => ⟨ht.1.1,ht.2⟩))
    (r.continuous.mono (fun _ ht => ⟨ht.2,ht.1.2⟩)) hU
  energy := splice_memLp hbT.le s.energy r.energy
  value := by
    intro t ht
    rcases le_or_gt t b with he|he
    · simpa only [splice_left he] using s.value t ⟨ht.1,he⟩
    · simpa only [splice_right he] using r.value t ⟨he,ht.2⟩
  curl := by
    intro t ht
    rcases le_or_gt t b with he|he
    · simpa only [splice_left he] using s.curl t ⟨ht.1,he⟩
    · simpa only [splice_right he] using r.curl t ⟨he,ht.2⟩
  curl_continuous := splice_continuous (s.curl_continuous.mono (fun _ ht => ⟨ht.1.1,ht.2⟩))
    (r.curl_continuous.mono (fun _ ht => ⟨ht.2,ht.1.2⟩)) hω
  curl_energy a ha i := splice_memLp hbT.le (s.curl_energy a ha i) (r.curl_energy i)
  momentum := r.joined_momentum h hb hbT hF hU
  normal := by
    intro t ht
    rcases le_or_gt t b with he|he
    · simpa only [splice_left he,hα t he,hβ t he] using s.normal t ⟨ht.1,he⟩
    · rw [splice_right he]
      exact r.normal t ⟨he.le,ht.2⟩
  vorticity := r.joined_vorticity s hb hbT.le hβ

/-- Attach the controlled evolution to the unactuated solution with the
same prescribed force on the full interval. -/
theorem join {x : H Ω}
    (hs : Endpoint c ν b x F (fun _ => 0) (fun _ => 0) (val Ω z))
    (hΩ : IsOpen Ω) (hb : 0 < b) (hbT : b < T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hα : ∀ t ≤ b, α t = 0) (hβ : ∀ t ≤ b, β t = 0) :
    Endpoint c ν T x F α β (r.U T) := by
  obtain ⟨s,h₀,hend⟩ := hs
  have hv := (s.value b ⟨hb,le_rfl⟩).trans hend
  have hn : (s.u b).val 0 ∈ Solenoidal Ω := hv.symm ▸ val_mem Ω z
  let w : X Ω := ⟨(s.u b).val,(s.u b).property,hn⟩
  have hw : w = z := val_injective hΩ hv
  have hω : Spatial.curl Ω w = s.ω b :=
    (curl_agrees w _).mp (s.curl b ⟨hb,le_rfl⟩)
  rw [hw] at hω
  have hl := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hbT.le))
  have hr := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left hb.le))
  refine ⟨r.joined s (terminalFormula hb hl) hb.le hbT hr hα hβ
    (hend.trans r.initial.symm) (hω.symm.trans r.initial_curl.symm),?_,?_⟩
  · exact (splice_left hb.le s.U r.U).trans h₀
  · exact splice_right hbT s.U r.U

end ActiveSegment
end LocalizedBoundary.Free
