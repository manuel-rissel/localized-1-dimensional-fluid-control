module

public import Planar.WallData.Smooth
public import Planar.FreeControl.Smoothing

/-! # Continuity at the end of a controlled interval -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

open Planar.ArcControl
variable {x : Plane} {f g q : Plane → ℝ}

open Metric
variable {c : Wall dom}

variable {N φ : Q → ℝ → Plane → ℝ}

variable {η : Q → ℝ → H Ω} {a b : ℝ}

theorem prescribed_zero (dom : Domain Ω Γ) (hq : ∀ x ∈ frontier Ω, q x = 0) :
    Prescribed dom q 0 := by
  let h : ContDiff ℝ ∞ (fun _ : Plane => (0:ℝ)) := contDiff_const
  have he (x : Plane) : stream (fun _ => 0) x = 0 := by
    simp [stream,Spatial.gradient]
  refine ⟨_,h,fun y hy => by rw [normal,he,inner_zero_right,hq y hy],?_⟩
  have hz : (jet dom h).val 0 = 0 := by
    apply Lp.ext
    filter_upwards [jet_value dom h,Lp.coeFn_zero Vec 2 μΩ] with x hx ha
    exact hx.trans ((he x).trans ha.symm)
  rw [hz,sub_zero]
  exact (Solenoidal Ω).zero_mem

theorem zero_recover {v : H1 Ω} {y : Scalar Ω} (hu : Prescribed dom q v)
    (hc : IsCurl v y) (hq : ∀ x ∈ frontier Ω, q x = 0) : v = dom.tangent y := by
  have hh := reconstruct hu (prescribed_zero dom hq) (by simp)
  rwa [zero_add,(isCurl_iff _ _).mp hc] at hh

theorem load_continuity (hf : MemLp F 2 τ)
    (hη : Continuous (fun z : Q × ℝ => η z.1 z.2)) (q : Q) :
    L2limit T (𝓝 q) (fun p => F + η p) (F + η q) := by
  have h₁ : L2limit T (𝓝 q) (fun _ => F) F := by simp [L2limit]
  have he (p) : ContinuousOn (η p) (Icc 0 T) :=
    (continuous_slice (f := η) hη p).continuousOn
  have h₂ := l2_uniform (he q) he (joint_limit (a := η) hη (show Tendsto id (𝓝 q) (𝓝 q) from tendsto_id))
  exact h₁.add h₂ hf (fun _ => hf) (continuous_mem (he q)) (fun p => continuous_mem (he p))

/-- On an interval where both ends of the normal control vanish, the
endpoint depends continuously in V itself. -/
theorem controlled_map (h : Controls c T N φ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hη : Continuous (fun z : Q × ℝ => η z.1 z.2))
    (hs : ∀ p x, x ∈ frontier Ω → N p 0 x = 0)
    (he : ∀ p x, x ∈ frontier Ω → N p T x = 0) (x : X Ω) :
    ∃ A : C(Q,X Ω), ∀ p,
      (∃ z W u, Solution dom ν T (F+η p) (N p) (φ p) (curl Ω x) z W u) ∧
      ∀ z W u, Solution dom ν T (F+η p) (N p) (φ p) (curl Ω x) z W u →
        u 0 = tangentJet x ∧ u T = tangentJet (A p) := by
  have hg (p) := hf.add (continuous_mem (T := T) (continuous_slice (f := η) hη p).continuousOn)
  choose z W u hr using fun p => h.exists_solution hν hT (hg p) p (curl Ω x)
  have ht : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hc : Continuous (fun p => z p T) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have ht' := h.tendsto (p' := id) (p := p) tendsto_id hν hT.le (hg p) hg
      (hr p) hr tendsto_const_nhds (load_continuity hf hη p)
    exact ht'.1.tendsto_at ht
  refine ⟨⟨_,(reconstruction dom.curl_bijective).continuous.comp hc⟩,fun p =>
    ⟨⟨_,_,_,hr p⟩,fun y V v r => ?_⟩⟩
  have hh := (h.unique hν hT.le r (hr p)).1 ht
  constructor
  · rw [zero_recover (r.normal 0 h₀) (r.curl 0 h₀) (hs p),r.initial,Domain.tangent,
      reconstruction_curl]
  · rw [zero_recover (r.normal T ht) (r.curl T ht) (he p),hh]
    rfl

/-- Lemma 3.2(iii). Up to a the data are of finite energy. The
controls are written on the elapsed clock r = t-a. They may also vary
at the intermediate instants. The endpoint is continuous in both H¹ and
L². Each assertion about a solution is accompanied by existence. -/
theorem lemma_3_2_iii (h : Controls c (b-a) N φ) (hν : 0 < ν)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ T) (hf : MemLp F 2 τ)
    (hη : Continuous (fun z : Q × ℝ => η z.1 z.2))
    (hs : ∀ p x, x ∈ frontier Ω → N p 0 x = 0)
    (he : ∀ p x, x ∈ frontier Ω → N p (b-a) x = 0) (x : Solenoidal Ω) :
    ∃ (y : X Ω) (A : C(Q,X Ω)), Nonempty (EnergyVelocity Ω ν a x.val F) ∧
      (∀ s : EnergyVelocity Ω ν a x.val F, s.U a = val Ω y) ∧
      Continuous (fun p => val Ω (A p)) ∧
      ∀ p, (∃ z W u,
        Solution dom ν (b-a) ((fun r => F (a+r))+η p) (N p) (φ p) (curl Ω y) z W u) ∧
        ∀ z W u, Solution dom ν (b-a) ((fun r => F (a+r))+η p) (N p) (φ p) (curl Ω y) z W u →
          u 0 = tangentJet y ∧ u (b-a) = tangentJet (A p) := by
  have hf' := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right (hab.le.trans hb)))
  obtain ⟨S,hS⟩ := smoothing dom hν ha hf'
  obtain ⟨A,hA⟩ := controlled_map h hν (sub_pos.mpr hab) (shift hf ha.le hb) hη hs he (S x)
  exact ⟨S x,A,dom.exists_energy_velocity ha hν _ x.property _ hf',
    fun s => (hS x s).symm,(val Ω).continuous.comp A.continuous,hA⟩

end Planar.WallData
