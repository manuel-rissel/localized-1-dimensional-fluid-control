module

public import SingleControl.EnergyTorus

/-! # Euler arcs with a smooth time-dependent force, restriction and reversal -/

@[expose] public noncomputable section
namespace SingleControl.Energy.Torus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open ScalarForcing.Coast
open PhysicalControlReachability (rhs)
open PhysicalQuadratic (selfConvection selfConvection_smul)

open CanonicalLinearizedProjection (Family)
open PhysicalForcedReference (field)

def reparam (F : Family) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (c : ℝ) : Family where
  value := fun t => c • F.value (a t)
  smooth := contDiff_const.smul (F.smooth.comp ((ha.comp contDiff_fst).prodMk contDiff_snd))
  periodic := by
    intro t x n
    simp only [Pi.smul_apply,F.periodic]

theorem field_reparam (F : Family) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (c t : ℝ) :
    field (reparam F a ha c) t = c • field F (a t) := rfl

def bundle {S k Y F} (h : Path k S Y F) : Family :=
  ⟨fun t => (F t).val,h.smoothForce,fun _ => periodic _⟩

theorem field_bundle {S k Y F} (h : Path k S Y F) (t : ℝ) : field (bundle h) t = F t := rfl

structure Driven (F : Family) (τ : ℝ) (Y : ℝ → SmoothField) : Prop where
  force : ∀ t ∈ Icc (0:ℝ) τ, field F t ∈ solenoidalFields
  cont : ∀ n, ContinuousOn (fun t => realize n (field F t)) (Icc 0 τ)
  sol : ∀ t ∈ Icc (0:ℝ) τ, Y t ∈ solenoidalFields
  deriv : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) τ, HasDerivAt (fun s => realize n (Y s))
    (realize n (field F t) - selfConvection n (Y t) (smooth _) (periodic _)) t

variable {F : Family} {τ s : ℝ} {Y : ℝ → SmoothField}

theorem driven {k S Y F} (h : Path k S Y F) : Driven (bundle h) S Y := by
  refine ⟨fun t ht => (h.force t ht).1,h.continuous,h.motion.sol,?_⟩
  intro m t ht
  have hd := h.motion.deriv m t ht
  rwa [rhs,PhysicalPhaseSpace.projection_realize m _ (h.force t ht).1,zero_smul,sub_zero] at hd

theorem Driven.background (hy : Driven F τ Y) : Background τ Y :=
  ⟨hy.sol,fun n t ht => (hy.deriv n t ht).continuousAt.continuousWithinAt⟩

theorem reflected {t : ℝ} (ht : t ∈ Icc (0:ℝ) τ) : τ-t ∈ Icc (0:ℝ) τ :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩


def reflect (τ : ℝ) (F : Family) := reparam F (fun t => τ-t) (by fun_prop) 1

theorem field_reflect (τ : ℝ) (F : Family) (t : ℝ) :
    field (reflect τ F) t = field F (τ-t) := by rw [reflect,field_reparam,one_smul]

theorem Driven.reverse (hY : Driven F τ Y) : Driven (reflect τ F) τ (fun t => -Y (τ-t)) := by
  refine ⟨?_,?_,fun _ ht => solenoidalFields.neg_mem (hY.sol _ (reflected ht)),?_⟩
  · intro t ht
    rw [field_reflect]
    exact hY.force _ (reflected ht)
  · intro n
    simp only [field_reflect]
    exact (hY.cont n).comp (continuous_const.sub continuous_id).continuousOn (fun _ ht => reflected ht)
  intro n t ht
  rw [field_reflect]
  have hd := (hY.deriv n _ (reflected ht)).scomp t ((hasDerivAt_id' t).const_sub τ)
  have he : selfConvection n ((-1 : ℝ) • Y (τ-t) : SmoothField) (smooth _) (periodic _) =
      (-1 : ℝ)^2 • selfConvection n (Y (τ-t)) (smooth _) (periodic _) :=
    selfConvection_smul n _ (smooth _) (periodic _) _
  rw [show (-1 : ℝ) • Y (τ-t) = -Y (τ-t) from neg_one_smul ℝ (Y (τ-t)),neg_sq,one_pow,one_smul] at he
  rw [neg_one_smul] at hd
  simp only [he,map_neg]
  have hd' := hd.neg
  rw [neg_neg] at hd'
  exact hd'

theorem Driven.initial (hY : Driven F τ Y) (hs : s ≤ τ) : Driven F s Y :=
  ⟨fun _ ht => hY.force _ ⟨ht.1,ht.2.trans hs⟩,fun n => (hY.cont n).mono (Icc_subset_Icc_right hs),
   fun _ ht => hY.sol _ ⟨ht.1,ht.2.trans hs⟩,
   fun n _ ht => hY.deriv n _ ⟨ht.1,ht.2.trans hs⟩⟩

theorem shifted_time (hs : 0 ≤ s) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (τ-s)) :
    s+t ∈ Icc (0:ℝ) τ := ⟨add_nonneg hs ht.1,by linarith [ht.2]⟩

def slide (s : ℝ) (F : Family) := reparam F (fun t => s+t) (by fun_prop) 1

theorem field_slide (s : ℝ) (F : Family) (t : ℝ) :
    field (slide s F) t = field F (s+t) := by rw [slide,field_reparam,one_smul]

theorem Driven.tail (hY : Driven F τ Y) (hs : 0 ≤ s) :
    Driven (slide s F) (τ-s) (fun t => Y (s+t)) := by
  refine ⟨?_,?_,fun _ ht => hY.sol _ (shifted_time hs ht),?_⟩
  · intro t ht
    rw [field_slide]
    exact hY.force _ (shifted_time hs ht)
  · intro n
    simp only [field_slide]
    exact (hY.cont n).comp (continuous_const.add continuous_id).continuousOn
      (fun _ ht => shifted_time hs ht)
  intro n t ht
  rw [field_slide]
  have hd := (hY.deriv n _ (shifted_time hs ht)).scomp t ((hasDerivAt_id' t).const_add s)
  rw [one_smul] at hd
  exact hd

end SingleControl.Energy.Torus
