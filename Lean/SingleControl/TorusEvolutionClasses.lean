module
public import SingleControl.TorusEvolutionScale
public import SingleControl.TorusEvolutionAffine

/-! # Identifying physical Sobolev classes and L² paths -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open scoped Topology
variable {ν T R : ℝ} {j m : ℕ}

open Planar.PeriodicData
open ControlFoundations.SobolevObservations (H forget)
attribute [local irreducible] TorusSobolev.HasOrder
variable {a b s t : ℝ}

/-- The supplied force may have arbitrary divergence and mean. Reality is
the only restriction on the physical vector-valued Sobolev functions. -/
abbrev Load (j : ℕ) (T : ℝ) :=
  {f : Path (H j) 0 T // ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (forget j (f t))}

def force (f : Load j T) (t : ℝ) : L2 := forget j (f.val t)

theorem force_mem (f : Load j T) : MemL2Hs j T (force f) :=
  ForceBochner.memL2Hs_iff.mpr ⟨f.val,Lp.memLp f.val,EventuallyEq.rfl⟩

theorem load_exists {f : ℝ → L2} (hf : MemL2Hs j T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    ∃ F : Load j T, force F =ᵐ[volume.restrict (Icc 0 T)] f := by
  obtain ⟨w,hw,he⟩ := ForceBochner.memL2Hs_iff.mp hf
  have hg : (fun t => forget j (hw.toLp w t)) =ᵐ[volume.restrict (Icc 0 T)] f := by
    filter_upwards [hw.coeFn_toLp,he] with t ht h
    rw [ht]
    exact h
  exact ⟨⟨hw.toLp _,by filter_upwards [hg,hr] with t ht h; rwa [ht]⟩,hg⟩

/-- A genuine Sobolev-valued time class on an arbitrary delayed interval. -/
theorem square_lift {f : ℝ → L2} (hf : Square j (volume.restrict (Icc a b)) f) :
    ∃ w : Path (H j) a b, (fun t => forget j (w t)) =ᵐ[volume.restrict (Icc a b)] f := by
  classical
  let w : ℝ → H j := fun t => if h : MemHs j (f t) then
    ⟨f t,(SobolevNorm.memHs_iff_subspace _ _).mp h⟩ else 0
  have he : (fun t => (w t).val) =ᵐ[volume.restrict (Icc a b)] f := by
    filter_upwards [hf.2.1] with t ht
    unfold w
    erw [dite_eq_left ht]
  have hw : MemLp w 2 (volume.restrict (Icc a b)) := by
    apply (memLp_two_iff_integrable_sq_norm
      (ForceBochner.measurable_lift w (hf.1.congr he.symm))).mpr
    apply (hf.2.2.div_const (period^2)).congr
    filter_upwards [he] with t ht
    rw [← ht,ForceBochner.norm_eq,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 period_pos.ne')]
  refine ⟨hw.toLp w,?_⟩
  filter_upwards [hw.coeFn_toLp,he] with t ht h
  rw [ht]
  exact h

theorem path_error {F G : Path (H j) a b} {f g : ℝ → L2}
    (hf : (fun t => forget j (F t)) =ᵐ[volume.restrict (Icc a b)] f)
    (hg : (fun t => forget j (G t)) =ᵐ[volume.restrict (Icc a b)] g) :
    (∫ t in Icc a b, hsNorm j (f t - g t)^2) = period^2 * dist F G ^ 2 := by
  rw [dist_sq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf,hg] with t ht hs
  rw [← ht,← hs,← map_sub,SobolevObservations.hsNorm_eq,mul_pow]

theorem load_error (F G : Load j T) :
    (∫ t in Icc 0 T, hsNorm j (force F t - force G t)^2) =
      period^2 * dist F G ^ 2 :=
  path_error (F := F.val) (G := G.val) EventuallyEq.rfl EventuallyEq.rfl

end SingleControl.TorusEvolution
