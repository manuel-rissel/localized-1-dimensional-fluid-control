module

public import Planar.InteriorProof.SeedWindow

/-! # Translation of compact families of strong-start variational solutions -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

variable {K : Type} [MetricSpace K] [CompactSpace K] {w y : X Ω}

/-- The subset of terminal families given by strong-start variational
solutions. The duration and force are in elapsed time coordinates. -/
def family (K : Type) [MetricSpace K] (ν T : ℝ)
    (y : X Ω) (F : ℝ → H Ω) (w : X Ω) : Set C(K,X Ω) :=
  {U | ∃ α : K → ℝ → ℝ, Coeff T α ∧ ∀ k,
    ∃ u : EnergyVelocity Ω ν T (val Ω y) (load F (val Ω w) (α k)),
      val Ω (U k) = u.U T}

omit [CompactSpace K] in
theorem solve (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (y w : X Ω) {α : K → ℝ → ℝ} (ha : Coeff T α) :
    ∃ U : C(K,X Ω), ∀ k,
      ∃ u : EnergyVelocity Ω ν T (val Ω y) (load F (val Ω w) (α k)),
        val Ω (U k) = u.U T := by
  let hF (k : K) := load_mem (ha.pulses k) hf (val Ω w)
  let u (k : K) := Classical.choice
    (dom.exists_energy_velocity hT hν _ (val_mem Ω y) _ (hF k))
  let p (k : K) := Classical.choice (dom.strong_evolution hν T hT y _ (hF k) (u k))
  have ht : T ∈ Icc (0:ℝ) T := ⟨hT.le,le_rfl⟩
  have hc : Continuous (fun k => (p k).z T) :=
    (continuous_paths dom hν hT hf ha p).comp
      ((continuous_const (y := (⟨T,ht⟩ : ↥(Icc (0:ℝ) T)))).prodMk continuous_id)
  exact ⟨⟨_,(reconstruction dom.curl_bijective).continuous.comp hc⟩,
    fun k => ⟨u k,(p k).recover dom T ht⟩⟩

omit [CompactSpace K] in
theorem nonempty (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (y w : X Ω) : (family K ν T y F w).Nonempty := by
  obtain ⟨U,hu⟩ := solve dom hν hT hf y w (coeff_zero (K := K) T)
  exact ⟨U,_,coeff_zero T,hu⟩

private theorem combine_load (F : ℝ → H Ω) (W : H Ω) (α β : ℝ → ℝ) :
    load F W (α + β) = load (load F W α) W β := by
  funext t
  simp only [load,Pi.add_apply,add_smul,add_assoc]

/-- An arbitrary continuously varying scalar multiple of the original
profile can be added in the strong norm, uniformly over a compact family. -/
theorem available (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hw : curl Ω w ∈ TestSpace Ω) (y : X Ω) :
    w ∈ directions (family K ν T y F w) := by
  apply of_jump
  intro U hU A ε hε
  obtain ⟨α,ha,hu⟩ := hU
  choose u hval using hu
  let q (k : K) := Classical.choice
    (dom.strong_evolution hν T hT y _ (load_mem (ha.pulses k) hf _) (u k))
  let R := reconstruction dom.curl_bijective
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp R.toContinuousLinearMap.uniformContinuous ε hε
  obtain ⟨s,hs,hwin⟩ := window dom hν hT hf ha hw q ‖A‖ δ hδ
  obtain ⟨g,β,hg,hβ,hβ₀,hgs,hgT,hg₁⟩ := step hs.1 hs.2
  have he := ha.add hβ A
  obtain ⟨V,hV⟩ := solve dom hν hT hf y w he
  refine ⟨V,⟨_,he,hV⟩,(ContinuousMap.dist_lt_iff hε).mpr ?_⟩
  intro k
  have hv := hV k
  rw [combine_load] at hv
  obtain ⟨v,hv⟩ := hv
  have hpulse : Pulse T (A k • β) := by
    have hsub : tsupport (A k • β) ⊆ tsupport β :=
      tsupport_smul_subset_right (fun _ => A k) β
    exact ⟨contDiff_const.smul hβ.smooth,hβ.compact.of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans hβ.support⟩
  have hf' := load_mem (ha.pulses k) hf (val Ω w)
  have hf'' := load_mem hpulse hf' (val Ω w)
  obtain ⟨p⟩ := dom.strong_evolution hν T hT y _ hf'' v
  have hpq : p.z s = (q k).z s := by
    refine causal dom hν hT hf'' hf' p (q k) (Ioo_subset_Icc_self hs) ?_
    intro t ht
    simp [load,hβ₀ _ ht.2]
  have hgc (t : ℝ) : HasDerivAt (fun t => A k * g t) ((A k • β) t) t :=
    (hg t).const_mul (A k)
  have hM (t : ℝ) (_ : t ∈ Icc 0 T) : |A k * g t| ≤ ‖A‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg₁ t)).trans
      (by simpa only [Real.norm_eq_abs] using A.norm_coe_le_norm k)
  have hj := hwin k hgc hpulse.smooth.continuous hM (by rw [hgs,mul_zero]) p hpq
  have ht : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
  rw [hgT,mul_one, ← p.value T ht _ hv, ← (q k).value T ht _ (hval k),
    ← map_smul, ← map_add, ← dist_eq_norm] at hj
  have hn := hd hj
  change dist (U k + A k • w) (V k) < ε
  change dist (reconstruction dom.curl_bijective (curl Ω (V k)))
    (reconstruction dom.curl_bijective (curl Ω (U k + A k • w))) < ε at hn
  rwa [reconstruction_curl,reconstruction_curl,dist_comm] at hn

end Planar.Interior.Seed
