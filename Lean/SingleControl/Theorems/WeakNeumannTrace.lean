module
public import SingleControl.Theorems.WeakNeumannTests

/-! # Scalar trace on the full boundary

The wall is parametrized by the regular angular coordinate of the divergence
theorem. Its speed enters every arclength integral. Restriction of a smooth
function is bounded for the H¹ norm by applying the vector estimate to
one component, and the smooth restrictions have dense domain.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.WeakNeumann
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace Planar.Interior
open scoped Sobolev Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {G : WallGeometry Ω} {z : H¹(region Ω)}
  {φ : Plane → ℝ} {a : WallL2}

def point (G : WallGeometry Ω) (t : WallParameter) : Plane := G.γ t.val

theorem point_continuous (G : WallGeometry Ω) : Continuous (point G) :=
  G.regular.continuous.comp continuous_subtype_val

/-- Full scalar trace, agreeing with pointwise evaluation on smooth tests. -/
def IsTrace (dom : Domain Ω Γ) (G : WallGeometry Ω) (B : H¹(region Ω) →L[ℝ] WallL2) : Prop :=
  ∀ {z φ}, Restricts dom z φ → ⇑(B z) =ᵐ[angularMeasure] φ ∘ point G

private def graph (dom : Domain Ω Γ) (G : WallGeometry Ω) :
    Submodule ℝ (H¹(region Ω) × WallL2) where
  carrier := {p | ∃ φ, Restricts dom p.1 φ ∧ ⇑p.2 =ᵐ[angularMeasure] φ ∘ point G}
  zero_mem' := by
    refine ⟨fun _ => 0,⟨contDiff_const,?_,fun i => ?_⟩,Lp.coeFn_zero _ _ _⟩
    · change ⇑(base dom 0) =ᵐ[volume.restrict Ω] _
      rw [map_zero]
      exact Lp.coeFn_zero _ _ _
    change ⇑(diff dom i 0) =ᵐ[volume.restrict Ω] _
    rw [map_zero]
    exact (Lp.coeFn_zero ℝ 2 (volume.restrict Ω)).trans (Eventually.of_forall fun x => by simp)
  add_mem' := by
    rintro ⟨z,a⟩ ⟨w,b⟩ ⟨φ,hφ,ha⟩ ⟨ψ,hψ,hb⟩
    refine ⟨φ+ψ,⟨hφ.smooth.add hψ.smooth,?_,fun i => ?_⟩,(Lp.coeFn_add a b).trans (ha.add hb)⟩
    · change ⇑(base dom (z+w)) =ᵐ[volume.restrict Ω] _
      rw [map_add]
      exact (Lp.coeFn_add _ _).trans (hφ.value.add hψ.value)
    change ⇑(diff dom i (z+w)) =ᵐ[volume.restrict Ω] _
    rw [map_add]
    refine (Lp.coeFn_add _ _).trans (((hφ.derivative i).add (hψ.derivative i)).trans ?_)
    filter_upwards with x
    rw [fderiv_add (hφ.smooth.differentiable (by simp) x) (hψ.smooth.differentiable (by simp) x)]
    rfl
  smul_mem' := by
    rintro k ⟨z,a⟩ ⟨φ,hφ,ha⟩
    refine ⟨k • φ,⟨hφ.smooth.const_smul k,?_,fun i => ?_⟩,(Lp.coeFn_smul k a).trans ?_⟩
    · change ⇑(base dom (k • z)) =ᵐ[volume.restrict Ω] _
      rw [map_smul]
      exact (Lp.coeFn_smul _ _).trans (hφ.value.mono fun _ hx => congrArg (k • ·) hx)
    · change ⇑(diff dom i (k • z)) =ᵐ[volume.restrict Ω] _
      rw [map_smul]
      refine (Lp.coeFn_smul _ _).trans ?_
      filter_upwards [hφ.derivative i] with x hx
      rw [fderiv_const_smul (hφ.smooth.differentiable (by simp) x) k,Pi.smul_apply,hx]
      rfl
    exact ha.mono fun _ hx => congrArg (k • ·) hx

private theorem lift_bound (dom : Domain Ω Γ) (h : Restricts dom z φ) :
    ∃ A : Background Ω, (∀ x, ‖A.V x‖ = ‖φ x‖) ∧ ‖A.j‖^2 ≤ 3*‖z‖^2 := by
  let V := fun x => φ x • unit 0
  have hs : ContDiff ℝ ∞ V := h.smooth.smul contDiff_const
  obtain ⟨j,hj,hd⟩ := dom.smooth_jet hs
  have he (x : Plane) : ‖V x‖ = ‖φ x‖ := by simp [V,norm_smul,unit]
  have hb : ‖j.val 0‖ ≤ ‖z‖ := by
    refine le_trans ?_ (base_le dom z)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hj,h.value] with x hx hx'
    rw [hx,hx',he]
  have hg (i : Fin 2) : ‖j.val i.succ‖ ≤ ‖z‖ := by
    refine le_trans ?_ (diff_le dom z i)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hd i,h.derivative i] with x hx hx'
    have he' : fderiv ℝ V x (axis i) = fderiv ℝ φ x (axis i) • unit 0 :=
      congrArg (fun T : Plane →L[ℝ] Vec => T (axis i))
        ((h.smooth.differentiable (by simp) x).hasFDerivAt.smul_const (unit 0)).fderiv
    simp [hx,hx',he',norm_smul,unit]
  refine ⟨⟨j,V,hs,hj,hd⟩,he,?_⟩
  change ‖j.val‖^2 ≤ _
  rw [norm_jet_sq,show (3:ℝ)*‖z‖^2 = ‖z‖^2 + ‖z‖^2 + ‖z‖^2 by ring]
  exact add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hg 0) 2)) (pow_le_pow_left₀ (norm_nonneg _) (hg 1) 2)

theorem trace_exists (dom : Domain Ω Γ) (G : WallGeometry Ω) (hf : WallFlux Ω G.γ) :
    ∃ B, IsTrace dom G B := by
  let S := graph dom G
  let i := (LinearMap.fst ℝ (H¹(region Ω)) WallL2).comp S.subtype
  let v := (LinearMap.snd ℝ (H¹(region Ω)) WallL2).comp S.subtype
  have hp {z φ} (h : Restricts dom z φ) : ∃ a, (z,a) ∈ S ∧ ⇑a =ᵐ[angularMeasure] φ ∘ point G := by
    have hm := (h.smooth.continuous.comp (point_continuous G)).memLp_of_hasCompactSupport
      (μ := angularMeasure) (p := 2) (HasCompactSupport.of_compactSpace _)
    exact ⟨hm.toLp _,⟨φ,h,hm.coeFn_toLp⟩,hm.coeFn_toLp⟩
  have hi : DenseRange i := by
    intro z
    obtain ⟨w,hw,he⟩ := approximation dom z
    apply mem_closure_of_tendsto hw
    filter_upwards with n
    obtain ⟨φ,hφ⟩ := he n
    obtain ⟨a,ha,_⟩ := hp hφ
    exact ⟨⟨(w n,a),ha⟩,rfl⟩
  obtain ⟨M,hM,h⟩ := G.trace_bound dom hf
  have hb : ∃ C : ℝ, ∀ x, ‖v x‖ ≤ C * ‖i x‖ := by
    refine ⟨√(M*3),?_⟩
    rintro ⟨⟨z,a⟩,φ,hφ,ha⟩
    obtain ⟨A,hA,hj⟩ := lift_bound dom hφ
    change ‖a‖ ≤ √(M*3) * ‖z‖
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc,Lp.norm_sq_eq_integral_norm_sq]
    refine Eq.trans_le (integral_congr_ae ?_) ((h A).trans (mul_le_mul_of_nonneg_left hj hM))
    filter_upwards [ha] with t ht
    rw [ht,hA]
    rfl
  refine ⟨v.extendOfNorm i,?_⟩
  intro z φ hφ
  obtain ⟨a,ha,he⟩ := hp hφ
  let x : S := ⟨(z,a),ha⟩
  change ⇑(v.extendOfNorm i (i x)) =ᵐ[angularMeasure] _
  rw [LinearMap.extendOfNorm_eq hi hb]
  exact he

end SingleControl.Theorems.WeakNeumann
