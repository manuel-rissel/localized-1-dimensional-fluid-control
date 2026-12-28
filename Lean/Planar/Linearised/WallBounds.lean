module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Physical
public import FlowAnalysis.UniformSobolevPullback

/-! # Spatial Sobolev jets on a bounded fluid domain

For a smooth scalar field we keep the L² classes of its actual spatial
derivatives through order m. Their finite ℓ² product norm uses the
operator norm on each space of multilinear forms. The parameters of
a smooth family enter the joint derivatives only through evaluation,
so the family is continuous in this norm.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (read read_ae joint_read)
open FlowAnalysis.DifferentiatedPullback
open scoped ContDiff

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 350000

def fields : Submodule ℝ (Plane → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by change ContDiff ℝ ∞ (fun _ : Plane => (0:ℝ)); exact contDiff_const
  add_mem' := fun {u v} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) => hu.add hv
  smul_mem' := fun a _ (hu : ContDiff ℝ ∞ _) => hu.const_smul a

abbrev Smooth := ↥fields

theorem smooth (v : Smooth) : ContDiff ℝ ∞ v.val := v.property

abbrev Jets (Ω : Set Plane) (m : ℕ) :=
  PiLp 2 (fun j : Fin (m+1) => Lp (Plane [×(j:ℕ)]→L[ℝ] ℝ) 2 (volume.restrict Ω))

/-- The j-th Fréchet derivative as an actual L² class on Ω. -/
def order (j : ℕ) : Smooth →ₗ[ℝ] Lp (Plane [×j]→L[ℝ] ℝ) 2 μΩ where
  toFun v := WallData.read dom ((smooth v).continuous_iteratedFDeriv (by simp : (j:ℕ∞ω) ≤ ∞))
  map_add' u v := by
    unfold WallData.read
    rw [← map_add]
    congr 1
    apply ContinuousMap.ext
    intro x
    exact congrFun (iteratedFDeriv_add ((smooth u).of_le (by simp : (j:ℕ∞ω) ≤ ∞))
      ((smooth v).of_le (by simp))) x.val
  map_smul' a v := by
    unfold WallData.read
    rw [RingHom.id_apply,← map_smul]
    congr 1
    apply ContinuousMap.ext
    intro x
    exact iteratedFDeriv_const_smul_apply ((smooth v).of_le (by simp : (j:ℕ∞ω) ≤ ∞)).contDiffAt

theorem order_ae (j : ℕ) (v : Smooth) :
    ⇑(order dom j v) =ᵐ[μΩ] iteratedFDeriv ℝ j v.val :=
  read_ae dom ((smooth v).continuous_iteratedFDeriv (by simp))

def jet (m : ℕ) : Smooth →ₗ[ℝ] Jets Ω m where
  toFun v := WithLp.toLp 2 (fun j => order dom j v)
  map_add' u v := by ext1 j; exact map_add (order dom j) u v
  map_smul' a v := by ext1 j; exact map_smul (order dom j) a v

/-- The full inhomogeneous Sobolev norm, including order zero. -/
theorem jet_norm_sq (m : ℕ) (v : Smooth) :
    ‖jet dom m v‖ ^ 2 = jetEnergy μΩ m v.val := by
  rw [PiLp.norm_sq_eq_of_L2,jetEnergy,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change ‖order dom j v‖ ^ 2 = _
  rw [Lp.norm_sq_eq_integral_norm_sq]
  exact integral_congr_ae ((order_ae dom j v).mono fun x hx => congrArg (fun z => ‖z‖ ^ 2) hx)

include dom in
theorem jet_integrable (v : Smooth) (j : ℕ) :
    Integrable (fun x => ‖iteratedFDeriv ℝ j v.val x‖ ^ 2) μΩ :=
  (((smooth v).continuous_iteratedFDeriv (by simp : (j:ℕ∞ω) ≤ ∞)).norm.pow 2).continuousOn
    |>.integrableOn_compact dom.bounded.isCompact_closure |>.mono_set subset_closure

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The spatial j-tensor is the joint tensor restricted to the spatial
summand. This proves joint continuity even in operator norm. -/
theorem spatial_continuous {F : P × Plane → ℝ} (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    Continuous (fun p : P × Plane => iteratedFDeriv ℝ j (fun y => F (p.1,y)) p.2) := by
  let L := ContinuousLinearMap.inr ℝ P Plane
  let Q := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ) (fun _ : Fin j => L)
  apply (Q.continuous.comp (hF.continuous_iteratedFDeriv (by simp : (j:ℕ∞ω) ≤ ∞))).congr
  rintro ⟨p,x⟩
  let G : P × Plane → ℝ := fun z => F ((p,0)+z)
  have hg : ContDiff ℝ ∞ G := hF.comp (contDiff_const.add contDiff_id)
  have he : (fun y => F (p,y)) = G ∘ L := by
    funext y
    simp [G,L]
  change Q (iteratedFDeriv ℝ j F (p,x)) = iteratedFDeriv ℝ j (fun y => F (p,y)) x
  rw [he,L.iteratedFDeriv_comp_right hg x (by simp)]
  simp only [G,iteratedFDeriv_comp_add_left,L,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
    zero_add,add_zero]
  rfl

theorem jet_continuous (m : ℕ) (v : P → Smooth)
    (h : ContDiff ℝ ∞ (fun p : P × Plane => (v p.1).val p.2)) :
    Continuous (fun t => jet dom m (v t)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  exact joint_read dom (fun p => (smooth (v p)).continuous_iteratedFDeriv
    (by simp : ((j:ℕ):ℕ∞ω) ≤ ∞)) (spatial_continuous h j)

end Planar.Linearised.Wall.Sobolev
