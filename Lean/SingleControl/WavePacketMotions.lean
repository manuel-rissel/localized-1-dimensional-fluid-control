module
public import SingleControl.WavePacketTravel
public import SingleControl.WavePacketRoute

/-! # Uniform forward and backward motions on the selected class -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket
open Filter Set Word
open scoped ContDiff

variable {J : Type} [Fintype J] {U K : Set ℝ} {w : J → ℝ → ℝ} {H : Ham}
    {d R κ T ε : ℝ}

/-- The list W is executed n times. The target clock in each block advances
by T/n. Its signed speed is c on the chosen class and zero elsewhere. -/
def Motion (K : Set ℝ) (w : J → ℝ → ℝ) (i₀ : J) (H : Ham) (d κ T ε c : ℝ)
    (n : ℕ) (W : List (Leg U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z : ℝ × ℝ, κ ≤ z.2 → ∃ u : ℝ → ℝ × ℝ, u 0 = z ∧
    (∀ s, HasDerivAt u ((if w i t = w i₀ t then c else 0) • field H (u s)) s) ∧
    (w i t ≠ w i₀ t → ∀ s, u s = z) ∧
    TracksPath (w i t,t) W T ε (min κ d) n u

/-- A signed word common to the entire half-cylinder above the requested
clearance. All the original amplitudes have compact support in U. -/
theorem signed_motion (i₀ : J) (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ K, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) K ∨ ∀ t ∈ K, w i t ≠ w i₀ t)
    (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    (hd : 0 < d) (hr : d < R) (hz : ∀ x D, D ≤ d ∨ R ≤ D → H x D = 0)
    (hκ : 0 < κ) (ht : 0 < T) (hε : 0 < ε) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ W : List (Leg U), Motion K w i₀ H d κ T ε c n W := by
  obtain ⟨b,hb,hx,ha⟩ := selected_field i₀ hu hk hs hw hn he h hp (hd.trans hr)
    (fun x D hD => hz x D (Or.inr hD))
  obtain ⟨A,hA⟩ := weight_bound hk hs hw
  filter_upwards [track_all_depths hb hx h hp hd hr hz A c hκ ht hε] with n hn'
  obtain ⟨W,hW⟩ := hn'
  refine ⟨plan W,?_⟩
  intro i t hK z hclear
  have hb' : |b (w i t,t)| ≤ 1 := by rw [ha i t hK]; split <;> simp
  obtain ⟨u,h₀,hdv,hf⟩ := hW _ (hA i t hK) hb' z hclear
  have eq : c * b (w i t,t) = if w i t = w i₀ t then c else 0 := by
    rw [ha i t hK]
    split <;> simp
  rw [eq] at hdv
  refine ⟨u,h₀,hdv,?_,hf.route⟩
  intro hne s
  have hc : ContDiff ℝ ∞ (fun x => (if w i t = w i₀ t then c else 0) • field H x) :=
    (contDiff_const (c := if w i t = w i₀ t then c else (0 : ℝ))).smul h.field_smooth
  exact (Path.fixed (s := s) hc hdv (by simp [hne])).symm.trans h₀

/-- A common mesh can be used for both orientations. No upper bound
on initial depth or choice of angular fundamental domain is required. -/
theorem two_directions (i₀ : J) (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ K, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) K ∨ ∀ t ∈ K, w i t ≠ w i₀ t)
    (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    (hd : 0 < d) (hr : d < R) (hz : ∀ x D, D ≤ d ∨ R ≤ D → H x D = 0)
    (hκ : 0 < κ) (ht : 0 < T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ F B : List (Leg U),
      Motion K w i₀ H d κ T ε 1 n F ∧ Motion K w i₀ H d κ T ε (-1) n B := by
  have hw' := signed_motion i₀ hu hk hs hw hn he h hp hd hr hz hκ ht hε
  filter_upwards [eventually_gt_atTop 0,hw' 1,hw' (-1)] with n hn' hf hb
  obtain ⟨F,hF⟩ := hf
  obtain ⟨B,hB⟩ := hb
  exact ⟨hn',F,B,hF,hB⟩

end SingleControl.WavePacket
