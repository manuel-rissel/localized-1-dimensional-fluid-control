module

public import SingleControl.CollarProbeApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform translation of the probe list and the normal cut on the branch chart
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {ho : IsOpen U} {hs : U ⊆ Ioo B.low B.high}
  {a : Aligned f c θ} {P : Projection (a.standard B ho hs) z f R}

theorem below_eventually (M : ℝ) (hr : 0 < r) : ∀ᶠ h : ℝ in 𝓝[>] 0, M*h < r := by
  have ht : Tendsto (fun h => M*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul M
  exact ht.eventually (gt_mem_nhds hr)

theorem probe_push (hr : 0 < R) (hz : (a.standard B ho hs).Matches z K) (hk : K ⊆ U)
    (dom : Domain Ω Γ) (k : Probe I) (i : Inlet.Fibre p t) (hu : u ∈ K) :
    P.push (Signed.motion dom p k).Z (c.ξ (B.a i u)) = -B.probe i (V dom p k) u := by
  rw [boundary_push a ho hs P hz hr _ _ hu hk,Inlet.Band.probe,
    Signed.motion_components dom p k (Aligned.interior B i (hs (hk hu)))]
  simp [Inlet.Band.probe]

theorem probe_expansion (band : Band f Ω E δ R) (hz : (a.standard B ho hs).Matches z K)
    (hk : K ⊆ U) (dom : Domain Ω Γ) (T : ℝ) (b : Coeff I)
    (P : Projection (a.standard B ho hs) z f R) (he : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ u ∈ K, ∀ x,
      dist x (c.ξ (B.a i u)) ≤ ρ →
      ProbeFollows dom p P h T ε x b (vectors dom B i u b) := by
  induction b generalizing ε with
  | nil =>
    exact ⟨1,zero_lt_one,Eventually.of_forall (fun _ _ _ _ x _ => follows_nil dom p P _ _ he x)⟩
  | cons m b ih =>
    rcases m with ⟨k,r⟩
    obtain ⟨ρ,hρ,ht⟩ := ih (half_pos he)
    let g := probeFlow dom p k
    obtain ⟨ρ',hρ',ht'⟩ := P.expansion band g (Signed.motion dom p k).smooth (r*T) (half_pos he)
    refine ⟨min ρ' (ρ/2),lt_min hρ' (half_pos hρ),?_⟩
    filter_upwards [eventually_small,ht,ht',
      below_eventually (|r*T| * (Signed.motion dom p k).bounded.choose) (half_pos hρ)]
      with h hh h₀ h₁ h₂
    intro i u hu x hx
    have hξ := (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self
      (Aligned.interior B i (hs (hk hu)))))).1
    apply follows_cons he
    · intro s hs'
      have h₃ := h₁ _ hξ x (hx.trans (min_le_left _ _)) s hs'
      rw [probe_push (P := P) band.positive hz hk dom k i hu] at h₃
      simpa only [smul_smul,smul_neg,neg_smul,neg_neg,mul_comm,mul_left_comm,mul_assoc] using h₃
    · apply h₀ _ _ hu
      have h₃ := short_dist g (r*T) hh.1 x (right_mem_Icc.mpr zero_le_one)
      rw [short_end] at h₃
      exact (dist_triangle _ x _).trans ((add_le_add (h₃.trans h₂.le) (hx.trans
        (min_le_right _ _))).trans_eq (add_halves _))

theorem cut_expansion (band : Band f Ω E δ R) (hz : (a.standard B ho hs).Matches z K)
    (hk : K ⊆ U) (dom : Domain Ω Γ) (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (P : Projection (a.standard B ho hs) z f R) (T r : ℝ) (he : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ u ∈ K, ∀ x,
      dist x (c.ξ (B.a i u)) ≤ ρ → ∀ s ∈ Icc (0:ℝ) 1,
      dist (P.scaled h (shortPath m.flow (r*T) h x s))
        (P.scaled h x + T • s • r • B.Xtest i (Separate.Y dom p) u) ≤ ε := by
  obtain ⟨ρ,hρ,ht⟩ := P.expansion band m.flow m.smooth (r*T) he
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [ht] with h h₁
  intro i u hu x hx s hs'
  have hξ := (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self
    (Aligned.interior B i (hs (hk hu)))))).1
  rw [Signed.cut_test dom hY m B i (hs (hk hu)),← boundary_push a ho hs P hz
    band.positive m.Z i hu hk]
  simpa only [smul_smul,mul_comm,mul_left_comm,mul_assoc] using h₁ _ hξ x hx s hs'

end SingleControl.CollarWave
