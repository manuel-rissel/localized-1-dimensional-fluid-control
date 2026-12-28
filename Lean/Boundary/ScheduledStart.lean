module
public import Boundary.FreePrefix
public import Boundary.ActiveGluing
public import Boundary.Program

/-!
# Starting the controlled motion at a strong velocity

The controls are continuous and their supports are contained in the
closed interval of the schedule. They therefore vanish up to and
including its first time. A solution is needed only on that interval,
starting at the corresponding value of the free evolution.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

variable {c : Chart Ω Γ} {F : ℝ → H Ω} {S b : ℝ} {x : H Ω} {w : ℝ → X Ω}

omit spatialPair in
theorem Spatial.zero_before {d : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hs : tsupport f ⊆ Icc d b) :
    ∀ t ≤ d, f t = 0 := by
  have hi := interior_maximal ((subset_tsupport f).trans hs) hf.isOpen_support
  rw [interior_Icc] at hi
  exact fun t ht => Function.notMem_support.mp fun hn => ht.not_gt (hi hn).1

theorem FreePrefix.start_curl (hw : FreePrefix c ν b x F w) (hb : 0 < b) (hS : 0 < S) :
    Tendsto (fun δ : ℝ => curl Ω (w (b-δ*S))) (𝓝[>] 0) (𝓝 (curl Ω (w b))) :=
  ((curl Ω).continuous.tendsto _).comp (hw.start hb hS)

theorem FreePrefix.join (hw : FreePrefix c ν b x F w) (ho : IsOpen Ω)
    (hb : 0 < b) (hS : 0 < S) (hf : MemLp F 2 (volume.restrict (Icc 0 b))) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ α β : ℝ → ℝ, Continuous α → Continuous β →
      tsupport α ⊆ Icc (b-δ*S) b → tsupport β ⊆ Icc (b-δ*S) b →
      ∀ r : Free.ActiveSegment c ν (b-δ*S) b F (w (b-δ*S)) α β,
        Endpoint c ν b x F α β (r.U b) := by
  have ht : Tendsto (fun δ : ℝ => b-δ*S) (𝓝[>] 0) (𝓝 b) := by
    have hd : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,sub_zero] using (hd.mul_const S).const_sub b
  filter_upwards [ht.eventually (lt_mem_nhds hb),self_mem_nhdsWithin] with δ hd hδ
  have hdb : b - δ*S < b := sub_lt_self b (mul_pos hδ hS)
  intro α β ha hb' hs ht' r
  exact r.join (hw.2 _ ⟨hd,hdb.le⟩) ho hd hdb hf (zero_before ha hs) (zero_before hb' ht')

end LocalizedBoundary
