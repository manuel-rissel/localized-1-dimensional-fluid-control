module
public import Planar.FixedWall.Control
public import Planar.InteriorPhysical
public import Boundary.FreeSolution

/-!
# A single fixed field on a prescribed final interval

In a bounded domain the controlled field is another square-integrable
body force. We keep the variational velocity on the original clock.
Its positive-time curl paths and homogeneous trace equations describe
the same trajectory. All the choices of the field precede the fluid data.
-/

@[expose] public noncomputable section
namespace SingleControl.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Planar.Interior.WallEvolution
open Planar.WallData Planar.FreeControl Planar.Approximation Planar.Approximation.Bounded
open scoped Topology ContDiff
variable {Ω Γ : Set Plane} {ν T b ε : ℝ} {F : ℝ → H Ω} {x : H Ω}
variable {k : ℕ} {w y : X Ω}
set_option maxHeartbeats 1600000

/-- The bounded-domain solution from Section 2. Its weak velocity satisfies
the variational equation for all tangent tests. It admits regular curl
paths away from time zero, satisfies the distributional momentum and both
zero wall conditions, and is unique in the energy class. -/
def Solves (Ω : Set Plane) (ν T : ℝ) (x : H Ω) (G : ℝ → H Ω) (y : X Ω) : Prop :=
  ∃ a : EnergyVelocity Ω ν T x G, a.U T = val Ω y ∧ RegularAfter a ∧
    (∃ s : InteriorFlow Ω ν T G, s.U = a.U) ∧
    ∀ e : EnergyVelocity Ω ν T x G,
      EqOn a.U e.U (Icc 0 T) ∧ a.w =ᵐ[volume.restrict (Icc 0 T)] e.w

theorem energy_solution (dom : Domain Ω Γ) (hν : 0 < ν)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (a : EnergyVelocity Ω ν T x F) (hy : a.U T = val Ω y) :
    Solves Ω ν T x F y := by
  obtain ⟨c⟩ := dom.chart
  obtain ⟨s,hs⟩ := a.solution dom (dom.strong_evolution hν) hf c
  refine ⟨a,hy,regular_after dom hν hf a,?_,fun e => a.unique e dom hν hf⟩
  refine ⟨⟨s.U,s.u,s.ω,s.Dω,s.continuous,s.energy,s.value,s.curl,
    s.curl_continuous,s.curl_energy,s.momentum,?_,?_⟩,hs⟩
  · exact fun t ht => (normalTrace_zero_iff c _).mp (s.normal t ht)
  · filter_upwards [s.vorticity] with t ht
    intro i q hq hk
    simpa using ht i q hq hk

/-- Fixed-data local saturation supplies compact families. Proposition 3.3
corrects within the range of the observation, so its rows can be dependent. -/
theorem strong_endpoint (dom : Domain Ω Γ)
    (hw : FixedWall.Profiles (fun _ : Unit => w))
    (hs : LocallySaturating dom {w}) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) (u : X Ω)
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : X Ω) (hε : 0 < ε) :
    ∃ α : ℝ → ℝ, Pulse T α ∧ ∃ t : X Ω, ‖t-v‖ < ε ∧ L t = L v ∧
      ∃ e : EnergyVelocity Ω ν T (val Ω u) (load F (val Ω w) α), e.U T = val Ω t := by
  obtain ⟨c⟩ := wall_exists dom
  let W := fun _ : Unit => w
  have hs' : LocallySaturating dom (range W) := by
    rwa [show range W = {w} from range_const]
  let z : Solenoidal Ω := ⟨val Ω u,val_mem Ω _⟩
  have hh := FixedWall.hypothesis_of_patch (x := z) c
    (FixedWall.hasPatch hν hf hw hs') hν hf
  obtain ⟨t,⟨a,ha,α,hα,hαs,hr⟩,he,hL⟩ :=
    proposition_3_3 hν hT hf hh L v ε hε
  have hp : ∀ i, Pulse T (α i) := fun i => ⟨(hα i).1,(hα i).2.1,(hα i).2.2⟩
  obtain ⟨e⟩ := dom.exists_energy_velocity hT hν z.val z.property _
    (Multiple.drive_mem hp hf W)
  have ht := (interior_run_iff (x := z) (W := fun i => val Ω (W i))
    c hν hf ha (fun i => (hα i).1) hαs e _).mp hr
  refine ⟨α (),hp (),t,he,hL,?_⟩
  have eq : load F (val Ω w) (α ()) = Multiple.drive F W α := by
    funext r
    simp [load,Multiple.drive,W]
  rw [eq]
  exact ⟨e,ht⟩

/-- Identify the velocity of a complete solution by a given free prefix
and a variational solution on the time-translated terminal interval. -/
theorem joining (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b) (hbt : b < T)
    (hx : x ∈ Solenoidal Ω) (hf₀ : MemLp F 2 (volume.restrict (Icc 0 b)))
    {G : ℝ → H Ω} (hg : MemLp G 2 (volume.restrict (Icc 0 T)))
    (h₁ : EqOn G F (Icc 0 b)) (e : EnergyVelocity Ω ν b x F) {u : X Ω}
    (hu : val Ω u = e.U b)
    (hend : ∃ a : EnergyVelocity Ω ν (T-b) (val Ω u) (fun t => G (b+t)),
      a.U (T-b) = val Ω y) : Solves Ω ν T x G y := by
  obtain ⟨d⟩ := dom.exists_energy_velocity (hb.trans hbt) hν x hx G hg
  obtain ⟨d₁,hd₁,_⟩ := d.restrict_time hbt.le
  obtain ⟨d₁',hd₁'⟩ := Multiple.change_drive h₁ d₁
  have hstart : val Ω u = d.U b :=
    hu.trans (((e.unique d₁' dom hν hf₀).1 ⟨hb.le,le_rfl⟩).trans (congrFun (hd₁'.trans hd₁) b))
  rw [hstart] at hend
  obtain ⟨a,ha⟩ := hend
  obtain ⟨d₂,hd₂,_⟩ := d.restart dom hg (show b ∈ Icc 0 T from ⟨hb.le,hbt.le⟩)
  have he := (d₂.unique a dom hν (Planar.FreeControl.shift hg hb.le le_rfl)).1
    ⟨sub_nonneg.mpr hbt.le,le_rfl⟩
  simp only [hd₂,add_sub_cancel] at he
  exact energy_solution dom hν hg d (he.trans ha)

/-- Delay until b, solve on the shortened clock, and identify the full
solution on each leg by uniqueness. The prescribed force never stops. -/
theorem delayed_endpoint (dom : Domain Ω Γ)
    (hw : FixedWall.Profiles (fun _ : Unit => w))
    (hs : LocallySaturating dom {w}) (hν : 0 < ν) (hb : 0 < b) (hbt : b < T)
    (hx : x ∈ Solenoidal Ω) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : X Ω) (hε : 0 < ε) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Solves Ω ν T x (load F (val Ω w) α) y ∧ ‖y-v‖ < ε ∧ L y = L v := by
  have hf₀ := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hbt.le))
  obtain ⟨e⟩ := dom.exists_energy_velocity hb hν x hx F hf₀
  let u := strongValue Ω (e.U b)
  have hu : val Ω u = e.U b := e.strong_value dom (dom.strong_evolution hν) hf₀ b ⟨hb,le_rfl⟩
  have hF := Planar.FreeControl.shift hf hb.le le_rfl
  obtain ⟨α,hα,y,hd,hL,hend⟩ :=
    strong_endpoint dom hw hs hν (sub_pos.mpr hbt) hF u L v hε
  let β := fun t => α (t-b)
  have hβ : Control T (T-b) β := by
    simpa only [sub_sub_cancel,β] using Seed.shift_control hα T
  have hsub : tsupport β ⊆ Ioo b T := by simpa only [sub_sub_cancel] using hβ.support
  have hp : Pulse T β :=
    ⟨hβ.smooth,hβ.compact,hsub.trans (Ioo_subset_Ioo hb.le le_rfl)⟩
  let G := load F (val Ω w) β
  have hg := load_mem hp hf (val Ω w)
  have h₁ : EqOn G F (Icc 0 b) := by
    intro t ht
    have hz : β t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht.2.not_gt (hsub h).1)
    simp [G,load,hz]
  have h₂ : load (fun t => F (b+t)) (val Ω w) α = (fun t => G (b+t)) := by
    funext t
    simp [G,load,β]
  rw [h₂] at hend
  exact ⟨β,hβ.smooth,hβ.compact,hsub,y,joining dom hν hb hbt hx hf₀ hg h₁ e hu hend,hd,hL⟩

end SingleControl.Interior
