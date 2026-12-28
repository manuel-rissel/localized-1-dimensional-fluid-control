module
public import SingleControl.ConeHeatLift
public import SingleControl.PulseTrain

/-! # Classical solvability on arbitrary passive slots -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open SingleControl.Pulse SingleControl.Pulse.Cartesian
set_option maxHeartbeats 600000

variable {L δ : ℝ} {f : Frame L} {A E Γ : Set Plane} {Y : Plane → Plane}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}
  {ζ : Plane → ℝ} {φ b : ℝ → ℝ} {e ρ c t : ℝ}

def signal (b : ℝ → ℝ) (c ρ t : ℝ) := c / ρ * b (t / ρ^2)
def elapsed (e ρ : ℝ) (u : Flow) (t : ℝ) := u (t - (e - ρ^2))

theorem signal_smooth (hb : Shape b) (c ρ : ℝ) : ContDiff ℝ ∞ (signal b c ρ) :=
  contDiff_const.mul (hb.smooth.comp (contDiff_id.div_const _))

theorem signal_off (hb : Shape b) (c ρ : ℝ) : signal b c ρ =ᶠ[𝓝 0] 0 := by
  have hn : (0:ℝ) ∉ tsupport b := fun hx => (lt_irrefl _) (hb.support hx).1
  have ht : Tendsto (fun t : ℝ => t/ρ^2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const (ρ^2)).tendsto 0
  filter_upwards [ht.eventually ((isClosed_tsupport b).isOpen_compl.mem_nhds hn)] with t h
  simp [signal,image_eq_zero_of_notMem_tsupport h]

lemma elapsed_mem (ht : t ∈ Icc (e-ρ^2) e) : t - (e - ρ^2) ∈ Icc (0:ℝ) (ρ^2) :=
  ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩

lemma elapsed_mem' (ht : t ∈ Ioo (e-ρ^2) e) : t - (e - ρ^2) ∈ Ioo (0:ℝ) (ρ^2) :=
  ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩

lemma signal_shift (hr : 0 < ρ) (b : ℝ → ℝ) (c t e : ℝ) :
    signal b c ρ (t - (e - ρ^2)) = c / ρ * b (Cylinder.phase e ρ t) := by
  have he : (t - (e - ρ^2)) / ρ^2 = Cylinder.phase e ρ t := by
    unfold Cylinder.phase
    field_simp
    ring
  rw [signal,he]

lemma closed_fluid (tube : Tube f A E δ) : A ⊆ closure (interior A) := by
  intro x hx
  by_cases h : x ∈ interior A
  · exact subset_closure h
  have hw : x ∈ frontier A := ⟨subset_closure hx,h⟩
  rw [← tube.wall_interior] at hw
  exact hw.1

theorem classical (tube : Tube f A E δ) (hb : Shape b) (hr : 0 < ρ)
    (hζ : ContDiff ℝ ∞ ζ) (hw : ∀ s, ζ (f.point s) = φ s)
    (a : Lifted (interior A) (ρ^2) M Y (signal b c ρ) ζ) (e : ℝ) :
    ClassicalFlow A (c • Y) b e ρ (elapsed e ρ a.value) ∧
    BoundaryData f (elapsed e ρ a.value) (c • φ) b e ρ := by
  have ha := signal_smooth hb c ρ
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact (a.joint ha.continuous hζ.continuous).comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
      (fun _ ht => ⟨elapsed_mem ht.1,closed_fluid tube ht.2⟩)
  · intro x hx
    rw [elapsed,sub_self]
    exact a.init (signal_off hb c ρ).eq_of_nhds (closed_fluid tube hx)
  · exact fun _ ht x _ => (a.smooth hζ (elapsed_mem' ht)).differentiable (by simp) x
  · exact fun _ ht x _ => ((a.smooth hζ (elapsed_mem' ht)).fderiv_right
      (m := ∞) (by simp)).differentiable (by simp) x
  · intro t ht x hx
    have hd := (a.equation ha hζ (elapsed_mem' ht) hx).comp t
      ((hasDerivAt_id' t).sub_const (e-ρ^2))
    refine hd.congr_deriv ?_
    rw [mul_one,signal_shift hr,Pi.smul_apply,map_smul,smul_eq_mul]
    unfold elapsed
    ring
  · intro t ht s
    have hx : f.point s ∈ frontier (interior A) := by
      rw [tube.wall_interior,tube.wall]
      exact mem_range_self _
    rw [elapsed,a.wall (elapsed_mem ht) hx,hw,signal_shift hr,Pi.smul_apply,smul_eq_mul]
    ring

theorem solvable (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (a : Field M Y) (hζ : ContDiff ℝ ∞ ζ) (hw : ∀ s, ζ (f.point s) = φ s)
    {m : ℕ} (d : ListData m) : Solvable f A Y d (fun _ => φ) δ := by
  intro j ρ hr
  obtain ⟨v⟩ := lifted h (pow_pos hr.1 2) a (signal_smooth (d.valid j) (d.A j) ρ)
    (signal_off (d.valid j) (d.A j) ρ) hζ
  exact ⟨_,classical tube (d.valid j) hr.1 hζ hw v 0⟩

end SingleControl.Cone.Passive
