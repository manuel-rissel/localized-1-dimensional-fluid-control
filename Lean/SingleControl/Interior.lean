module
public import SingleControl.InteriorEnergy
public import Planar.Dependency.Setup
public import Planar.Dependency.Differences
public import Planar.TwoDisk.Bounded

/-!
# Interior control and three independent weights

The rotor centres are chosen before the viscosity, duration, tolerance,
force, initial data, target and observations. The proof applies two rotations
in a translated chart, then transports the resulting local saturation via
the fixed-data argument. The physical domain is never translated.
-/

@[expose] public noncomputable section
namespace SingleControl.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Planar.Interior.WallEvolution Planar.Interior.Shifts
open Planar.Interior.TwoDisk Planar.Dependency
open scoped Topology ContDiff
variable {Ω Γ ω₀ : Set Plane} {z : Plane} {a : ℝ}
set_option maxHeartbeats 1600000

/-- Smoothness is the existence at every boundary point of a smooth
defining function with nonvanishing gradient. No control arc is prescribed. -/
structure SmoothDomain (Ω : Set Plane) : Prop where
  isOpen : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  nonempty : Ω.Nonempty
  simplyConnected : SimplyConnectedSpace Ω
  smooth : ∀ z ∈ frontier Ω, ∃ ρ : Plane → ℝ,
    ContDiff ℝ ∞ ρ ∧ ρ z = 0 ∧ gradient ρ z ≠ 0 ∧ ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0

theorem SmoothDomain.wall (d : SmoothDomain Ω) : Domain Ω (frontier Ω) := by
  refine ⟨d.isOpen,d.bounded,d.nonempty,d.simplyConnected,d.smooth,
    ⟨univ,isOpen_univ,(univ_inter _).symm⟩,nonempty_frontier_iff.mpr ⟨d.nonempty,?_⟩⟩
  intro h
  exact NormedSpace.unbounded_univ ℝ Plane (h ▸ d.bounded)

/-- All cutoffs and disks use the Euclidean sum of squares. -/
def ClosedDisk (z : Plane) (r : ℝ) := {x | Profile.sq (x-z) ≤ r^2}

theorem choose_scale (ho : IsOpen ω₀) (hn : ω₀.Nonempty) :
    ∃ z : Plane, ∃ a : ℝ, 0 < a ∧ ClosedDisk z (3*a) ⊆ ω₀ := by
  obtain ⟨z,r,hr,h⟩ := Profile.choose_disk ho hn
  refine ⟨z,r/2,half_pos hr,?_⟩
  intro x hx
  exact h x (lt_of_le_of_lt hx (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)))

/-- The same scalar control attains the approximation and all observations.
The left endpoint b may be zero, including the entire interval. -/
def Controls (Ω : Set Plane) (W : H Ω) : Prop :=
  ∀ ν T ε : ℝ, 0 < ν → 0 < T → 0 < ε →
    ∀ k : ℕ, ∀ u₀ ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) →
    ∀ v : X Ω, ∀ L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k),
    ∀ b : ℝ, 0 ≤ b → b < T →
      ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
        ∃ y : X Ω, Solves Ω ν T u₀ (fun t => F t + α t • W) y ∧ ‖y-v‖ < ε ∧ L y = L v

/-- Work in a shorter terminal interval to allow the limiting case b = 0. -/
theorem of_saturation (dom : Domain Ω Γ) {w : X Ω}
    (hw : FixedWall.Profiles (fun _ : Unit => w))
    (hs : LocallySaturating dom {w}) : Controls Ω (val Ω w) := by
  intro ν T ε hν _ hε k u₀ hx F hf v L b hb hbt
  rw [restrict_Ioo_eq_restrict_Icc] at hf
  obtain ⟨d,hd,ht⟩ := exists_between hbt
  obtain ⟨α,hα,hk,hsub,hy⟩ :=
    delayed_endpoint dom hw hs hν (hb.trans_lt hd) ht hx hf L v hε
  exact ⟨α,hα,hk,hsub.trans (Ioo_subset_Ioo hd.le le_rfl),hy⟩

/-- Local saturation for a translated two-disk arrangement. The auxiliary
seed bound here is R/8, sufficient for the explicit profile. -/
theorem translated_saturation (dom : Domain Ω Γ)
    {A M C : Plane → Plane} {m n : ℂ} {b R L κ η d : ℝ}
    (h : Setup (disk 0 d) m n b R L κ η A M C) (hi : disk z d ⊆ Ω)
    {w : X Ω} (he : ⇑(val Ω w) =ᵐ[volume.restrict Ω] vectorEquiv ∘ moveChart z (A+M+C)) :
    LocallySaturating dom {w} := by
  let E := generated dom {w}
  have hc : IsClosed (E : Set (X Ω)) := Returns.closed (rule dom) {w}
  have hr : Returns.Stable (rule dom) E := Returns.stable (rule dom) {w}
  have hw : moveChart z (A+M+C) ∈ TwoDisk.wall E :=
    ⟨w,Returns.contains (rule dom) {w} (mem_singleton w),he⟩
  obtain ⟨y,hD,hd,ht⟩ := translated_differences h hi (wall_rotates hc hr) hw
  have hρ : 0 < R/8 := by linarith [h.geo.radius]
  have hC := move_inside h.small z
  obtain ⟨r,hr',hb,hs⟩ := shrink hρ hC.compact hC.inside
  let p := Complex.equivRealProdCLM n
  have hB : disk (z+p) r ⊆ Ω := move_disk
    ((subdisk_same hr' (show r ≤ b by linarith [h.geo.bound])).trans
      ((h.geo.inner h.geo.orbit).trans h.inside)) hi
  have hu : Supported (disk (z+p) r) (moveChart z C) := {hC with inside := hs}
  exact ⟨y,R/8-r,sub_pos.mpr hb,
    (closure_disk_small (sub_pos.mpr hb) (by linarith)).trans hD,
    local_of_differences hc (interacts hc hr) hr' hb hB hD hu (move_ne_zero h.nonzero z)
      (move_steady h.third z) hd ht⟩

/-- A field is realized by an H¹ jet, is smooth and supported in the
specified small region, and drives every admissible experiment. -/
def Works (Ω ω₀ : Set Plane) (W : Plane → Vec) : Prop :=
  ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ ω₀ ∧
    (∀ x, divergence W x = 0) ∧
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[volume.restrict Ω] W ∧ Controls Ω (val Ω w)

/-- The coefficients below are the fixed weights of the three vortices.
Only one overall scalar factor is permitted to depend on time. -/
def weighted (a : ℝ) (z : Plane) (s₁ s₂ s₃ : ℝ) : Plane → Vec :=
  vectorEquiv ∘ moveChart z (s₁ • outer a + s₂ • middle a + s₃ • seed a)

/-- Return-space witness for the translated profile and arbitrary weights. -/
theorem weighted_saturation (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω₀ : ClosedDisk z (3*a) ⊆ ω₀)
    {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    let W := weighted a z s₁ s₂ s₃
    ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ ω₀ ∧
      (∀ x, divergence W x = 0) ∧
      ∃ w : X Ω, ⇑(val Ω w) =ᵐ[volume.restrict Ω] W ∧ LocallySaturating d.wall {w} := by
  let dom := d.wall
  have hi : disk z (3*a) ⊆ ω₀ := fun x hx => hω₀ (show Profile.sq (x-z) ≤ (3*a)^2 from (show Profile.sq (x-z) < (3*a)^2 from hx).le)
  have h := (physical_setup ha).scale hs
  let u := moveChart z (s₁ • outer a + s₂ • middle a + s₃ • seed a)
  have hu : Supported ω₀ u := (move_inside h.whole z).mono (by rw [add_zero]; exact hi)
  obtain ⟨w,he,_⟩ := (hu.mono hsub).jet dom
  have hsat := translated_saturation dom h (hi.trans hsub) he
  have ht : tsupport (vectorEquiv ∘ u) ⊆ tsupport u := by
    apply closure_mono
    exact fun _ hx hzero => hx (by rw [Function.comp_apply,hzero,map_zero])
  have hl := ht.trans hu.inside
  have hc := hu.compact.of_isClosed_subset (isClosed_tsupport _) ht
  have hsm := vectorEquiv.contDiff.comp hu.smooth
  have hd : ∀ x, divergence (vectorEquiv ∘ u) x = 0 := by
    intro x
    rw [divergence,Fin.sum_univ_two,(TwoDisk.derivatives hu.smooth x).1,
      (TwoDisk.derivatives hu.smooth x).2]
    exact hu.sol x
  exact ⟨hsm,hc,hl,hd,w,he,hsat⟩

/-- Remark on nonzero weights, valid for each allowed centre and radius. -/
theorem weighted_control (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω₀ : ClosedDisk z (3*a) ⊆ ω₀)
    {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    Works Ω ω₀ (weighted a z s₁ s₂ s₃) := by
  obtain ⟨hsm,hc,hl,hd,w,he,hsat⟩ := weighted_saturation d hsub ha hω₀ hs
  exact ⟨hsm,hc,hl,hd,w,he,
    of_saturation d.wall (fun _ => ⟨_,hsm,hc,hl.trans hsub,hd,he⟩) hsat⟩

theorem unit_weights (a : ℝ) (z : Plane) : weighted a z 1 1 1 = Profile.W a z := by
  simp only [weighted,one_smul,← raw_sum]
  exact funext fun x => congrArg vectorEquiv (raw_translate a z x).symm

/-- Theorem 2.1, with the prescribed terminal-interval strengthening. -/
theorem theorem_2_1 (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω₀ : ClosedDisk z (3*a) ⊆ ω₀) :
    Works Ω ω₀ (Profile.W a z) := by
  rw [← unit_weights]
  exact weighted_control d hsub ha hω₀ (by norm_num)

/-- An arbitrary nonempty open control set supplies a single profile
before any of the time, data or observation parameters are chosen. -/
theorem any_region (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω) (ho : IsOpen ω₀) (hn : ω₀.Nonempty) :
    ∃ z : Plane, ∃ a : ℝ, 0 < a ∧ ClosedDisk z (3*a) ⊆ ω₀ ∧ Works Ω ω₀ (Profile.W a z) := by
  obtain ⟨z,a,ha,hω₀⟩ := choose_scale ho hn
  exact ⟨z,a,ha,hω₀,theorem_2_1 d hsub ha hω₀⟩

end SingleControl.Interior
