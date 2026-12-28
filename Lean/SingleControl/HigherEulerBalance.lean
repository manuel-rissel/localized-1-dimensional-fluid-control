module
public import SingleControl.HigherEulerParts
public import SingleControl.HigherEulerWall

/-! Integral time derivative of the actual rough solution in a fixed
transport frame. The net load is the source minus the linear correction. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Planar.Linearised Set Filter MeasureTheory
open scoped Interval Topology
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S
variable {U : Kernel S E} {N : Perturbation S E} {g : ℝ → E} {x : E} {s t : Time S}

variable {w : Time S → E}

def net (U : Kernel S E) (N : Perturbation S E) (g : ℝ → E) (w : I → E) (r : ℝ) :=
  g r - N.op (U.clip r) (w (U.clip r))

omit [CompleteSpace E] in
theorem net_int (U : Kernel S E) (N : Perturbation S E) (hg : IntegrableOn g (Icc 0 S))
    (hw : Continuous w) : IntegrableOn (net U N g w) (Icc 0 S) :=
  hg.sub ((N.strong.comp (U.clip_continuous.prodMk
    (hw.comp U.clip_continuous))).integrableOn_Icc)

def frame (U : Kernel S E) (b : I) (w : I → E) (r : ℝ) :=
  U.op b (U.clip r) (w (U.clip r))

omit [CompleteSpace E] in
theorem frame_cont (U : Kernel S E) (b : I) (hw : Continuous w) :
    Continuous (frame U b w) := U.carry_continuous b hw

omit [CompleteSpace E] in
theorem mild_iff (hg : IntegrableOn g (Icc 0 S)) (hw : Continuous w) :
    Mild U N x g s w ↔ ∀ t : I,
      w t = U.op t s x + (∫ r in (s:ℝ)..(t:ℝ), source U (net U N g w) t r) := by
  have hn : Continuous (fun a => N.op a (w a)) := N.strong.comp (continuous_id.prodMk hw)
  have he (t : I) :
      (∫ r in (s:ℝ)..(t:ℝ), source U (net U N g w) t r) =
      (∫ r in (s:ℝ)..(t:ℝ), source U g t r) -
      ∫ r in (s:ℝ)..(t:ℝ), U.carry t (fun a => N.op a (w a)) r := by
    rw [← intervalIntegral.integral_sub (between_int (source_int U hg t) s t)
      ((U.carry_continuous t hn).intervalIntegrable _ _)]
    simp only [source,net,map_sub,Kernel.carry]
  simp only [Mild,hw,true_and,he,add_sub_assoc]

theorem Mild.frame_eq (h : Mild U N x g s w) (hu : U.Transport)
    (hg : IntegrableOn g (Icc 0 S)) (b : I) {t : ℝ} (ht : t ∈ Icc 0 S) :
    frame U b w t = U.op b s x + (∫ r in (s:ℝ)..t, source U (net U N g w) b r) := by
  have hi := net_int U N hg h.1
  have he : (U.clip t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem U.time ht)
  rw [frame,(mild_iff hg h.1).mp h (U.clip t),map_add,hu.comp,
    ← (U.op b (U.clip t)).intervalIntegral_comp_comm
      (between_int (source_int U hi (U.clip t)) s (U.clip t)),he]
  simp only [source,hu.comp]

end SingleControl.HigherEuler

namespace SingleControl.HigherEuler
open Planar.Linearised Set MeasureTheory
open scoped Interval
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {U : Kernel S E} {N : Perturbation S E} {g : ℝ → E} {x : E} {s : Time S}
  {w : Time S → E}

theorem Mild.frame_primitive (h : Mild U N x g s w) (hu : U.Transport)
    (hg : IntegrableOn g (Icc 0 S)) (b : Time S) :
    Primitive (frame U b w) (source U (net U N g w) b) S := by
  intro t ht r hr
  have hi := source_int U (net_int U N hg h.1) b
  rw [h.frame_eq hu hg b hr,h.frame_eq hu hg b ht,add_sub_add_left_eq_sub]
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals
      (between_int hi s ⟨t,ht⟩) (between_int hi ⟨t,ht⟩ ⟨r,hr⟩)).symm |>.symm

end SingleControl.HigherEuler
