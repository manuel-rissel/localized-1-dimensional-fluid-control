module
public import SingleControl.SignedPacketPassage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform packet passage estimates at the physical mesh size -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl SingleControl.CollarWave
open SingleControl.Pulse.Cartesian
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {A E Γ S : Set Plane} {dom : Domain (interior A) Γ}
  {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
  {L δ B M T h h₀ C D θ K r R ℓ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {u : ι → ℝ} {a : ι → ℝ → ℝ} {b : ℝ → ℝ}
  {prep : Calibration.Preparation b} {Z : Plane → Plane} {W : Flow}
  {v : Cut.Passage (interior A)} {G : Plane → Plane}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {s : Pulse.Slot}
  {z : ℝ → Scalar (interior A)} {P : Fin n → ℝ → Scalar (interior A)}


theorem scale_down (hr : 0 < r) : Tendsto (fun h : ℝ => r*h) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul r).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos hr hh

/-- A fixed positive gain converts the mesh size h to the spatial
wavelength gain*h. The slot radius is fixed by the packet identity.
The estimate is uniform in the realized words and all slot data. -/
theorem packet_passage (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hB : 0 ≤ B) (hT : 0 < T) (hM : 0 < M) {gain : ℝ} (hg : 0 < gain) :
    ∃ C₀ ≥ 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {c : Arcs (interior A) Γ}
      {p : Densities c} {Y : H (interior A)} {S : Set Plane} {G : Plane → Plane}
      {v : Cut.Passage (interior A)} {duration C : ℝ},
      Execution dom p Y S G v (gain*h) M duration → Motion.Thin (interior A) S (M*(gain*h)) →
      C₀ ≤ C → PacketPassage dom c p Y f E δ B T (gain*h) h C duration
        (v.operator dom.isOpen) := by
  obtain ⟨U,hU,V,hV,hp⟩ := Calibration.packet_estimates tube dom hB hT M
  obtain ⟨H,hH,hd⟩ := Motion.velocity_displacement tube dom
  let C₀ := max U (max V (H*M*gain))
  have hu : U ≤ C₀ := le_max_left _ _
  have hv : V ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hc : H*M*gain ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C₀,hU.trans hu,?_⟩
  have ht := scale_down hg
  filter_upwards [ht.eventually ((scale_down hM).eventually hd),
    ht.eventually ((scale_down (pow_pos hT 6)).eventually hp),self_mem_nhdsWithin] with h hs he hh
  change 0 < h at hh
  intro c p Y S G v duration C ex thin hC
  refine ⟨ex.kick,fun z => ex.step.contraction (ex.acts z),?_,?_⟩
  · intro z
    refine (hs _ _ _ ex.step thin z _ (ex.acts z)).trans ?_
    rw [← mul_assoc H,← mul_assoc (H*M)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc.trans hC) hh.le)
      (norm_nonneg _)
  rintro s z ⟨ι,_,u,a,b,prep,K,Z,W,hw,hz⟩
  have hm : Calibration.Moves A S G (gain*h) M := by
    simpa only [fluid_closed tube] using ex.moves
  rw [← hw.radius] at he
  obtain ⟨⟨y,hy⟩,ht'⟩ := he hw
  have hz' := hz s.stop (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))
  exact ⟨⟨W,packet_transfer hy (hu.trans hC) hz⟩,
    (ht' hm ex.step (ex.acts _) hz').mono (hv.trans hC)⟩

end SingleControl.Signed
