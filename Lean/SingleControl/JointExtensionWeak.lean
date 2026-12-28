module
public import SingleControl.JointExtensionBounds

/-! # Strong terminal convergence from bounded loads with converging time integrals -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Joint
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Pulse.Cartesian SingleControl.Calibration
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}
    {K T M R : ℝ} {l : VelocityInterpolation Ω K}


variable {B : V Ω T →L[ℝ] Load Ω T} {u : V Ω T} {U : ℝ → H Ω}
    {x : H Ω} {F : Load Ω T}
    {B' : ℕ → V Ω T →L[ℝ] Load Ω T} {u' : ℕ → V Ω T} {U' : ℕ → ℝ → H Ω}
    {x' : ℕ → H Ω} {F' : ℕ → Load Ω T}

theorem bounds (dom : Domain Ω Γ) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hx : ∀ n, ‖x' n‖ ≤ R) (hf : ∀ n, ‖F' n‖ ≤ R) (hb : ∀ n, Bounded (B' n) M)
    (hu : ∀ n, Path l 1 (x' n) (u' n) (F' n + B' n (u' n)) (U' n)) :
    ∃ C D, SequenceBounds u' U' C D := by
  obtain ⟨C,hC,h⟩ := energy dom hT l M R
  have he (n) := h (hx n) (hf n) (hb n) (hu n)
  let D := ‖curl Ω‖ * C
  let H := R + M * ‖val Ω‖ * C
  have hd (n) : ‖(curl Ω).compLpL 2 (time T) (u' n)‖ ≤ D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (he n).1 (norm_nonneg (curl Ω)))
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(curl Ω).coeFn_compLpL (u' n)] with t ht
    rw [ht]
    exact (curl Ω).le_opNorm _
  have hh (n) : ‖F' n + B' n (u' n)‖ ≤ H :=
    (norm_add_le _ _).trans (add_le_add (hf n) ((drift_norm (hb n) hM _).trans
      (mul_le_mul_of_nonneg_left (he n).1 (by positivity))))
  refine ⟨C,D,hC,hd,fun n => (he n).2,fun n => (hu n).agrees.symm,?_⟩
  intro z
  refine ⟨_,?_,fun n => variation dom hT (hu n) hC (he n).2 (hd n) (hh n) z⟩
  unfold rateCost inverseNorm
  positivity

def prefixLoad (g : Load Ω T) (t : ℝ) (z : X Ω) := ∫ r in (0:ℝ)..t, g r z

private theorem rhs_sub {G : Load Ω T} (z : X Ω) :
    (fun r => rhs l 1 u G r z) =ᵐ[time T]
      (fun r => rhs l 1 u (F+G) r z) - (fun r => F r z) := by
  filter_upwards [Lp.coeFn_add F G] with r hv
  simp only [rhs,Pi.sub_apply,Pi.add_apply,add_apply,hv]
  abel

theorem tested {G : Load Ω T} (h : Path l 1 x u (F+G) U) :
    Tested l x u U G (prefixLoad F) := by
  intro t ht z
  have hs : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hi := IntegrableOn.mono_set ((eval_memLp z (Lp.memLp F)).integrable (by norm_num)) hs
  have hr := IntegrableOn.mono_set ((eval_memLp z h.dual).integrable (by norm_num)) hs
  have he := integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs
    (rhs_sub (F := F) (G := G) (u := u) (l := l) z))
  simp only [Pi.sub_apply] at he
  rw [integral_sub hr hi] at he
  rw [h.equation t ht,add_assoc]
  simp only [prefixLoad,intervalIntegral.integral_of_le ht.1,he,sub_add_cancel]


def LoadLimit (F' : ℕ → Load Ω T) (F : Load Ω T) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ z : X Ω,
    Tendsto (fun n => prefixLoad (F' n) t z) atTop (𝓝 (prefixLoad F t z))

theorem LoadLimit.prefix {F' : ℕ → Load Ω T} (hp : LoadLimit F' F)
    (u : ℕ → V Ω T) :
    PrefixLimit u (fun n => prefixLoad (F' n)) F 0 := by
  intro σ hσ w _ t ht z
  rw [zero_apply,add_zero]
  exact (hp t ht z).comp hσ

private theorem add_zeros (hw : Path l 1 x u (F + B u) U) : Solves l 1 x (B+0) (0+F) u := by
  exact (congrArg₂ (fun b g => Solves l 1 x b g u) (add_zero B) (zero_add F)).mpr ⟨U,hw⟩

theorem terminal (dom : Domain Ω Γ) {s : ℝ} (hs : 0 < s) (ht : s < T)
    (hx : x ∈ Solenoidal Ω) (hx' : Tendsto x' atTop (𝓝 x))
    (hM : 0 ≤ M) (h₁ : ∀ n, ‖x' n‖ ≤ R) (h₂ : ∀ n, ‖F' n‖ ≤ R)
    (hb : ∀ n, Bounded (B' n) M) (hb₀ : Bounded B M)
    {d : ℕ → Lp ℝ 2 (time T)} (hd : ∀ n, DriftDistance (B' n) B (d n))
    (hd₀ : Tendsto d atTop (𝓝 0)) (hF : LoadLimit F' F)
    (hu : ∀ n, Path l 1 (x' n) (u' n) (F' n + B' n (u' n)) (U' n))
    (hw : Path l 1 x u (F + B u) U)
    {f : Reset.Drive Ω T} {f' : ℕ → Reset.Drive Ω T}
    (hf : Tendsto f' atTop (𝓝 f))
    (a : ∀ n, FinalBalance l s (f' n) (u' n) (U' n)) (z : FinalBalance l s f u U) :
    Tendsto (fun n => Mesh.vorticity Ω (U' n) T) atTop (𝓝 (Mesh.vorticity Ω U T)) := by
  obtain ⟨C,D,h⟩ := bounds dom (hs.trans ht).le hM h₁ h₂ hb hu
  have htest (n) : Tested l (x' n) (u' n) (U' n)
      ((0 : Load Ω T) + B' n (u' n)) (prefixLoad (F' n)) := by
    rw [zero_add]
    exact tested (hu n)
  have hB : Bounded (B+0) M := by rw [add_zero]; exact hb₀
  have hw' := add_zeros hw
  exact terminal_convergence dom hs ht hx (D := B') (J := fun n => prefixLoad (F' n)) (F' := fun _ => 0) h htest hx'
    tendsto_const_nhds hd hd₀ (hF.prefix u') hB hw' hf a z


end SingleControl.Reflection.Joint
