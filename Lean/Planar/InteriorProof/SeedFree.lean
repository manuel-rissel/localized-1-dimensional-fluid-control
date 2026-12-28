module

public import Planar.InteriorProof.SeedFamily

/-! # Positive-time free advancement in the closure of physical families -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

variable {K : Type} [MetricSpace K] {w y : X Ω} {b : ℝ}

private theorem change {G : ℝ → H Ω} (he : EqOn F G (Icc 0 T))
    (a : EnergyVelocity Ω ν T x F) :
    ∃ b : EnergyVelocity Ω ν T x G, b.U = a.U := by
  refine ⟨{a with equation := ?_},rfl⟩
  intro K l t ht v
  rw [a.equation l t ht v]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  dsimp only
  rw [velocityRHS_apply,velocityRHS_apply,he (Icc_subset_Icc_right ht.2 hr)]

/-- A true free interval, in physical time, with endpoints in the
strong phase. The body force continues to act throughout. -/
def Advance (ν : ℝ) (F : ℝ → H Ω) (b T : ℝ) (u v : X Ω) : Prop :=
  ∃ a : EnergyVelocity Ω ν (T-b) (val Ω u) (fun t => F (b+t)), val Ω v = a.U (T-b)

theorem continuous_advance (dom : Domain Ω Γ) (hν : 0 < ν)
    (hb : 0 < b) (hbt : b < T) (hf : MemLp F 2 τ) :
    ∃ S : C(X Ω,X Ω), ∀ (u v : X Ω), Advance ν F b T u v ↔ S u = v := by
  let d := T-b
  have hd : 0 < d := sub_pos.mpr hbt
  obtain ⟨Δ,hΔ,hΔT⟩ := exists_between (sub_lt_self T hb)
  obtain ⟨S,hS⟩ := dom.terminal_values hν (dom.strong_evolution hν) hΔT hf
  have hΔ₀ := hd.trans hΔ
  have hst := Free.stability_of_curl dom hν hΔT hf
    (Free.half_curl dom hν (dom.strong_evolution hν) hΔT hf hS)
    (Free.short_curl dom hν (dom.strong_evolution hν) hΔ₀ hΔT hf hS)
  have hdΔ : d ∈ Ioo (0:ℝ) Δ := ⟨hd,hΔ⟩
  refine ⟨⟨fun v => S d (energy Ω v),(hst.continuous dom.curl_bijective hdΔ).comp
    (energy Ω).continuous⟩,?_⟩
  intro u v
  change Advance ν F b T u v ↔ S d (energy Ω u) = v
  unfold Advance
  have htt : T-d = b := sub_sub_cancel _ _
  rw [← show (fun r => F (T-d+r)) = (fun r => F (b+r)) by rw [htt]]
  constructor
  · rintro ⟨a,ha⟩
    exact val_injective dom.isOpen ((hS d hdΔ (energy Ω u) a).trans ha.symm)
  · rintro rfl
    obtain ⟨a⟩ := dom.exists_energy_velocity hd hν _ (val_mem Ω u) _
      (Free.shift_force hf hd.le (hΔ.trans hΔT).le)
    exact ⟨a,hS d hdΔ (energy Ω u) a⟩

theorem advance_actual (dom : Domain Ω Γ) (hν : 0 < ν)
    (hb : 0 < b) (hbt : b < T) (hf : MemLp F 2 τ) {U : C(K,X Ω)}
    (hu : U ∈ family K ν b y F w) :
    ∃ V ∈ family K ν T y F w, ∀ k, Advance ν F b T (U k) (V k) := by
  obtain ⟨α,ha,hu⟩ := hu
  have ha' : Coeff T α := by
    obtain ⟨J,hJ,hs,hj⟩ := ha.common
    have hsub : Ioo (0:ℝ) b ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hbt.le
    exact ⟨fun k => ⟨(ha.pulses k).smooth,(ha.pulses k).compact,
      (ha.pulses k).support.trans hsub⟩,ha.derivatives,J,hJ,hs.trans hsub,hj⟩
  obtain ⟨V,hV⟩ := solve dom hν (hb.trans hbt) hf y w ha'
  refine ⟨V,⟨_,ha',hV⟩,?_⟩
  intro k
  obtain ⟨u,hu⟩ := hu k
  obtain ⟨v,hv⟩ := hV k
  have hg := load_mem (ha.pulses k) hf (val Ω w)
  obtain ⟨v',hv',_⟩ := v.restrict_time hbt.le
  have hgb := hg.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hbt.le))
  have he : val Ω (U k) = v.U b := hu.trans (((u.unique v' dom hν hgb).1
    (show b ∈ Icc (0:ℝ) b from ⟨hb.le,le_rfl⟩)).trans (congrFun hv' b))
  unfold Advance
  rw [he]
  obtain ⟨a,ha₀,_⟩ := v.restart dom hg (show b ∈ Icc (0:ℝ) T from ⟨hb.le,hbt.le⟩)
  have ht : EqOn (fun t => load F (val Ω w) (α k) (b+t)) (fun t => F (b+t)) (Icc 0 (T-b)) := by
    intro t h
    exact load_tail (ha.pulses k) F _ (show b+t ∈ Icc b T from ⟨le_add_of_nonneg_right h.1,
      by linarith [h.2]⟩)
  obtain ⟨r,hr⟩ := change ht a
  refine ⟨r,?_⟩
  simp only [hr,ha₀,add_sub_cancel,hv]

theorem advance_closure [CompactSpace K] (dom : Domain Ω Γ) (hν : 0 < ν)
    (hb : 0 < b) (hbt : b < T) (hf : MemLp F 2 τ) {U V : C(K,X Ω)}
    (hu : U ∈ closure (family K ν b y F w))
    (ha : ∀ k, Advance ν F b T (U k) (V k)) :
    V ∈ closure (family K ν T y F w) := by
  obtain ⟨S,hS⟩ := continuous_advance dom hν hb hbt hf
  have hcont : Continuous (fun u : C(K,X Ω) => S.comp u) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact S.continuous.comp (by exact continuous_eval)
  have hv : S.comp U = V := ContinuousMap.ext fun k => (hS _ _).mp (ha k)
  rw [← hv]
  refine closure_minimal (s := family K ν b y F w)
    (t := (fun u : C(K,X Ω) => S.comp u) ⁻¹' closure (family K ν T y F w))
    ?_ (isClosed_closure.preimage hcont) hu
  intro u h
  obtain ⟨v,hv,hg⟩ := advance_actual dom hν hb hbt hf h
  have he : S.comp u = v := ContinuousMap.ext fun k => (hS _ _).mp (hg k)
  change S.comp u ∈ closure (family K ν T y F w)
  rw [he]
  exact subset_closure hv

end Planar.Interior.Seed
