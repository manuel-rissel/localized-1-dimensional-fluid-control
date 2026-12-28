module

public import Planar.Multiple.Window

/-! # Endpoint families and the short pulse lemma -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : C(K,X Ω)} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 320000

/-- The subset of terminal families given by strong-start variational
solutions. The duration and force are in elapsed time coordinates. -/
def family (K : Type) [MetricSpace K] (ν T : ℝ)
    (y : C(K,X Ω)) (F : ℝ → H Ω) (w : ι → X Ω) : Set C(K,X Ω) :=
  {U | ∃ α : K → ι → ℝ → ℝ, Packet T α ∧ ∀ k,
    ∃ u : EnergyVelocity Ω ν T (val Ω (y k)) (drive F w (α k)),
      val Ω (U k) = u.U T}

omit [Fintype ι] in
private theorem collect (dom : Domain Ω Γ) (hT : 0 < T)
    {G : K → ℝ → H Ω} (u : ∀ k, EnergyVelocity Ω ν T (val Ω (y k)) (G k))
    (p : ∀ k, CurlPath (u k))
    (hc : Continuous (fun x : Icc (0:ℝ) T × K => (p x.2).z x.1)) :
    ∃ U : C(K,X Ω), ∀ k, ∃ a : EnergyVelocity Ω ν T (val Ω (y k)) (G k),
      val Ω (U k) = a.U T := by
  have ht : T ∈ Icc (0:ℝ) T := ⟨hT.le,le_rfl⟩
  have hz : Continuous (fun k => (p k).z T) :=
    hc.comp ((continuous_const (y := (⟨T,ht⟩ : ↥(Icc (0:ℝ) T)))).prodMk continuous_id)
  let U : C(K,X Ω) := ⟨fun k => reconstruction dom.curl_bijective ((p k).z T),
    (reconstruction dom.curl_bijective).continuous.comp hz⟩
  refine ⟨U,fun k => ⟨u k,?_⟩⟩
  exact (p k).recover dom T ht

theorem solve (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (y : C(K,X Ω)) (w : ι → X Ω) {α : K → ι → ℝ → ℝ} (ha : Packet T α) :
    ∃ U : C(K,X Ω), ∀ k,
      ∃ u : EnergyVelocity Ω ν T (val Ω (y k)) (drive F w (α k)),
        val Ω (U k) = u.U T := by
  let G (k : K) := drive F w (α k)
  have hF (k : K) : MemLp (G k) 2 τ := drive_mem (ha.pulses k) hf w
  let u : ∀ k, EnergyVelocity Ω ν T (val Ω (y k)) (G k) := fun k => Classical.choice
    (dom.exists_energy_velocity hT hν _ (val_mem Ω (y k)) (G k) (hF k))
  let p : ∀ k, CurlPath (u k) := fun k =>
    Classical.choice (dom.strong_evolution hν T hT (y k) (G k) (hF k) (u k))
  exact collect (G := G) dom hT u p
    (continuous_paths (w := w) (y := y) (u := u) dom hν hf ha p)

theorem nonempty (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (y : C(K,X Ω)) (w : ι → X Ω) : (family K ν T y F w).Nonempty := by
  obtain ⟨U,hu⟩ := solve dom hν hT hf y w (α := fun (_ : K) (_ : ι) _ => 0) (fun _ => Seed.coeff_zero T)
  exact ⟨U,fun _ _ _ => 0,fun _ => Seed.coeff_zero T,hu⟩

/-- An arbitrary continuously varying scalar multiple of the selected
profile can be added in the strong norm, uniformly over a compact family. -/
theorem available [CompactSpace K] (j : ι) (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hw : curl Ω (w j) ∈ TestSpace Ω) (y : C(K,X Ω)) :
    w j ∈ directions (family K ν T y F w) := by
  apply of_jump
  intro U hU A ε hε
  obtain ⟨α,ha,hu⟩ := hU
  choose u hval using hu
  let q (k : K) := Classical.choice
    (dom.strong_evolution hν T hT (y k) _ (drive_mem (ha.pulses k) hf w) (u k))
  let R := reconstruction dom.curl_bijective
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp R.toContinuousLinearMap.uniformContinuous ε hε
  obtain ⟨s,hs,hwin⟩ := window j dom hν hT hf ha hw q ‖A‖ δ hδ
  obtain ⟨g,β,hg,hβ,hβ₀,hgs,hgT,hg₁⟩ := Seed.step hs.1 hs.2
  obtain ⟨γ,he,hcomb⟩ := ha.add hβ A j F w
  obtain ⟨V,hV⟩ := solve dom hν hT hf y w he
  refine ⟨V,⟨_,he,hV⟩,(ContinuousMap.dist_lt_iff hε).mpr ?_⟩
  intro k
  have hv := hV k
  rw [hcomb] at hv
  obtain ⟨v,hv⟩ := hv
  have hpulse : Pulse T (A k • β) := by
    have hsub : tsupport (A k • β) ⊆ tsupport β :=
      tsupport_smul_subset_right (fun _ => A k) β
    exact ⟨contDiff_const.smul hβ.smooth,hβ.compact.of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans hβ.support⟩
  have hf' := drive_mem (ha.pulses k) hf w
  have hf'' := load_mem hpulse hf' (val Ω (w j))
  obtain ⟨p⟩ := dom.strong_evolution hν T hT (y k) _ hf'' v
  have hpq : p.z s = (q k).z s := by
    refine Seed.causal dom hν hT hf'' hf' p (q k) (Ioo_subset_Icc_self hs) ?_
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
  change dist (U k + A k • w j) (V k) < ε
  change dist (reconstruction dom.curl_bijective (curl Ω (V k)))
    (reconstruction dom.curl_bijective (curl Ω (U k + A k • w j))) < ε at hn
  rwa [reconstruction_curl,reconstruction_curl,dist_comm] at hn

end Planar.Interior.Multiple
