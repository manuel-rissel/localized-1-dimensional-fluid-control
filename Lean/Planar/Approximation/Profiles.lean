module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Approximation.Trace
public import Planar.Approximation.Interval
public import Planar.Approximation.Matching
public import Planar.Approximation.Restart

/-! # Arbitrary finite volume and boundary controls in a bounded domain

The members of a family may have both parts. Set both traces equal to
zero for volume controls, or the volume part equal to zero for wall
controls. Spatial localisation may therefore be imposed on each profile
without any change to the argument.
-/

@[expose] public noncomputable section
namespace Planar.Approximation.Bounded
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData Planar.FreeControl
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
  {ι Q : Type} [Fintype ι] [TopologicalSpace Q]
  {ν T a b : ℝ} {F : ℝ → H Ω} {x : Solenoidal Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1500000

/-- No extra solenoidality condition on a body force is needed. -/
structure Profiles (c : Wall dom) (ι : Type) where
  body : ι → H Ω
  normal : ι → Plane → ℝ
  scalar : ι → Plane → ℝ
  smoothN : ∀ i, ContDiff ℝ ∞ (c.restriction (normal i))
  smoothφ : ∀ i, ContDiff ℝ ∞ (c.restriction (scalar i))
  balanced : ∀ i, c.Balanced (normal i)

def volumeLoad (W : ι → H Ω) (a : ℝ) (α : ι → ℝ → ℝ) (r : ℝ) :=
  ∑ i, α i (a+r) • W i

def wallLoad (q : ι → Plane → ℝ) (a : ℝ) (α : ι → ℝ → ℝ) (r : ℝ) (y : Plane) :=
  ∑ i, α i (a+r) * q i y

variable {P : Profiles c ι} {α : Q → ι → ℝ → ℝ}

theorem profile_controls (P : Profiles c ι) (h : Signals a b α) (D : ℝ) :
    Controls c D (fun p => wallLoad P.normal a (α p)) (fun p => wallLoad P.scalar a (α p)) := by
  let q := fun i => c.restriction (P.normal i)
  let g := fun i => c.restriction (P.scalar i)
  have hn : ∀ i, ContDiff ℝ ∞ (q i) := P.smoothN
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := P.smoothφ
  exact ⟨fun p t _ => Signals.integral_trace hn (L := c.L) P.balanced α a (p,t),
    Signals.smooth_trace hn α a,Signals.smooth_trace hg α a,
    h.joint_trace hn,h.joint_trace hg,h.spatial_trace hn,h.spatial_trace hg,
    (h.temporal_trace hg).1,(h.temporal_trace hg).2⟩

theorem wall_off (h : Signals a b α) (p : Q) (q : ι → Plane → ℝ)
    {r : ℝ} (hr : a+r ∉ Ioo a b) : wallLoad q a (α p) r = 0 := by
  funext y
  simp [wallLoad,fun i => h.off p i hr]

theorem volume_off (h : Signals a b α) (p : Q) (W : ι → H Ω)
    {r : ℝ} (hr : a+r ∉ Ioo a b) : volumeLoad W a (α p) r = 0 := by
  simp [volumeLoad,fun i => h.off p i hr]

/-- A physical trajectory in the formulation of §3.2. On [0,a] it is
the energy solution. On [a,t] it solves the weak vorticity equation with
both wall traces. The values of the velocity agree at the common time. -/
def Run (P : Profiles c ι) (ν a t : ℝ) (x : Solenoidal Ω) (F : ℝ → H Ω)
    (α : ι → ℝ → ℝ) (v : H Ω) : Prop :=
  ∃ (e : EnergyVelocity Ω ν a x.val F) (y : X Ω), e.U a = val Ω y ∧
    ∃ z W u, WallData.Solution dom ν (t-a)
      ((fun r => F (a+r)) + volumeLoad P.body a α)
      (wallLoad P.normal a α) (wallLoad P.scalar a α) (curl Ω y) z W u ∧
      u 0 = tangentJet y ∧ (u (t-a)).val 0 = v

def before (P : Profiles c ι) (ν : ℝ) (x : Solenoidal Ω) (F : ℝ → H Ω) (b : ℝ) :
    Set (Solenoidal Ω) :=
  {v | ∃ a ∈ Ioo 0 b, ∃ α : ι → ℝ → ℝ,
    Signals a b (fun _ : Unit => α) ∧ Run P ν a b x F α v.val}

def attainable (P : Profiles c ι) (ν T : ℝ) (x : Solenoidal Ω) (F : ℝ → H Ω) :
    Set (X Ω) :=
  {v | ∃ a ∈ Ioo 0 T, ∃ α : ι → ℝ → ℝ,
    (∀ i, ContDiff ℝ ∞ (α i) ∧ HasCompactSupport (α i) ∧ tsupport (α i) ⊆ Ioo 0 T) ∧
    (∀ i, tsupport (α i) ⊆ Icc a T) ∧ Run P ν a T x F α (val Ω v)}

def comparison (dom : Domain Ω Γ) (_b : ℝ) : C(TestSpace Ω,Solenoidal Ω) :=
  ⟨fun w => ⟨val Ω (reconstruction dom.curl_bijective w.val),val_mem Ω _⟩,
    ((val Ω).continuous.comp ((reconstruction dom.curl_bijective).continuous.comp
      continuous_subtype_val)).subtype_mk _⟩

/-- The hypothesis (3.5). No continuity of the velocities or choice of
a strong representative at time b is assumed. -/
def Hypothesis (P : Profiles c ι) (ν T : ℝ) (x : Solenoidal Ω) (F : ℝ → H Ω) : Prop :=
  ∀ b ∈ Ioo 0 T, ∀ γ : ℝ, 0 < γ → ∀ K : Set (TestSpace Ω), TestSet K →
    ∃ a ∈ Ioo 0 b, ∃ α : K → ι → ℝ → ℝ, SignalsOn T a b α ∧
      ∀ w, ∃ v : H Ω, Run P ν a b x F (α w) v ∧
        ‖v - val Ω (reconstruction dom.curl_bijective w.val.val)‖ < γ

/-- Literal strict-supremum formulation for arbitrary compact test families. -/
theorem hypothesis_iff_sup : Hypothesis P ν T x F ↔
    ∀ b ∈ Ioo 0 T, ∀ γ : ℝ, 0 < γ → ∀ K : Set (TestSpace Ω), TestSet K →
      ∃ a ∈ Ioo 0 b, ∃ α : K → ι → ℝ → ℝ, SignalsOn T a b α ∧
        ∃ v : K → H Ω, (∀ w, Run P ν a b x F (α w) (v w)) ∧
          (⨆ w, ENNReal.ofReal ‖v w - val Ω
            (reconstruction dom.curl_bijective w.val.val)‖) < ENNReal.ofReal γ := by
  have he (b : ℝ) (K : Set (TestSpace Ω)) :=
    uniform_tolerance_iff (T := T) (b := b) (Q := K) (ι := ι)
      (fun a α w v => Run P ν a b x F (α w) v)
      (fun w v => ‖v - val Ω (reconstruction dom.curl_bijective w.val.val)‖)
  exact ⟨fun h b hb γ hγ K hK => (he b K).mp (fun η hη => h b hb η hη K hK) γ hγ,
    fun h b hb γ hγ K hK => (he b K).mpr (fun η hη => h b hb η hη K hK) γ hγ⟩

omit [Fintype ι] in
theorem point_signals (h : Signals a b α) (p : Q) :
    Signals a b (fun _ : Unit => α p) :=
  ⟨fun _ => h.smooth p,fun _ => h.support p,fun i n =>
    (h.joint i n).comp (continuous_const.prodMk continuous_snd)⟩

/-- The weak endpoint in (3.5) is represented by a continuous family
of tangent velocities, even for boundary controls. -/
theorem uniform_of_approximation (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hu : Hypothesis P ν T x F) :
    Uniform T (comparison dom) (before P ν x F) := by
  intro b hb K hK γ hγ
  obtain ⟨a,ha,α,hα₀,h⟩ := hu b hb γ hγ K hK
  have hα := hα₀.extend ha.1 hb.2
  have hn (p : K) : wallLoad P.normal a (α p) 0 = 0 :=
    wall_off hα p _ (by simp)
  have he (p : K) : wallLoad P.normal a (α p) (b-a) = 0 :=
    wall_off hα p _ (by simp)
  obtain ⟨y,A,_,hy,hA,hout⟩ := WallData.lemma_3_2_iii
    (η := fun p => volumeLoad P.body a (α p)) (profile_controls P hα (b-a)) hν ha.1 ha.2 hb.2.le
    hf (hα.load P.body a) (fun p t _ => congrFun (hn p) t) (fun p t _ => congrFun (he p) t) x
  refine ⟨⟨fun p => ⟨val Ω (A p),val_mem Ω _⟩,hA.subtype_mk _⟩,fun p => ?_⟩
  obtain ⟨v,hr,hv⟩ := h p
  have heq : v = val Ω (A p) := by
    obtain ⟨e,y',he',z,W,u,hs,_,ht⟩ := hr
    have hey := val_injective dom.isOpen (he'.symm.trans (hy e))
    subst y'
    rw [← ht,((hout p).2 _ _ _ hs).2]
    rfl
  rw [heq] at hr hv
  exact ⟨⟨a,ha,α p,point_signals hα p,hr⟩,by
    change dist (val Ω (A p)) (val Ω (reconstruction dom.curl_bijective p.val.val)) < γ
    rwa [dist_eq_norm]⟩

end Planar.Approximation.Bounded
