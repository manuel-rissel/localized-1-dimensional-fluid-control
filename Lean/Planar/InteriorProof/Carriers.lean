module

public import Planar.InteriorProof.ReturnEstimate

/-! # Transported scalar tests and their material derivatives -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {K : Type} [MetricSpace K] {S : ℝ} {dom : Domain Ω Γ} {Y : Motion Ω}

/-- The material derivative along a reference velocity. -/
def material (Y : Motion Ω) (Z : Curve Ω K) (x : ℝ × K) : Scalar Ω :=
  Z.r x + (Z.q x).2.2.1 (Y.q x.1).1

/-- A smooth spatial test transported by the Euler flow. -/
def Travels (dom : Domain Ω Γ) (Y : Motion Ω) (S : ℝ) (P : Motion Ω) : Prop :=
  ∀ u ∈ Icc 0 S, P.q u ∈ valid dom ∧ P.r u = -(P.q u).2.2.1 (Y.q u).1

abbrev Carrier (dom : Domain Ω Γ) (Y : Motion Ω) (S : ℝ) :=
  {P : Motion Ω // Travels dom Y S P}

/-- The scalar values of the transported tests are dense at each time. -/
def Rich (dom : Domain Ω Γ) (Y : Motion Ω) (S : ℝ) : Prop :=
  ∀ u ∈ Icc 0 S, DenseRange (fun P : Carrier dom Y S => (P.val.q u).1)

def Good (dom : Domain Ω Γ) (S : ℝ) (Z : Curve Ω K) : Prop :=
  ∀ u ∈ Icc 0 S, ∀ k, Z.q (u,k) ∈ valid dom

def plus (Z W : Curve Ω K) : Curve Ω K where
  q x := Z.q x + W.q x
  r x := Z.r x + W.r x
  cont := Z.cont.add W.cont
  slope := Z.slope.add W.slope
  deriv t k := (Z.deriv t k).add (W.deriv t k)

theorem Good.plus {Z W : Curve Ω K} (hz : Good dom S Z) (hw : Good dom S W) :
    Good dom S (Passage.plus Z W) := fun u hu k => (valid dom).add_mem (hz u hu k) (hw u hu k)

variable {ι : Type} [Fintype ι]

def combine (P : ι → Motion Ω) (a b : ι → C(ℝ × K, ℝ))
    (hd : ∀ i t k, HasDerivAt (fun u => a i (u,k)) (b i (t,k)) t) :
    Curve Ω K where
  q x := ∑ i, a i x • (P i).q x.1
  r x := ∑ i, (b i x • ((P i).q x.1).1 + a i x • (P i).r x.1)
  cont := continuous_finsetSum _ fun i _ => (a i).continuous.smul ((P i).cont.comp continuous_fst)
  slope := continuous_finsetSum _ fun i _ =>
    ((b i).continuous.smul ((P i).cont.comp continuous_fst).fst).add
      ((a i).continuous.smul ((P i).slope.comp continuous_fst))
  deriv t k := by
    simp only [Prod.fst_sum, Prod.smul_fst]
    apply HasDerivAt.fun_sum
    intro i _
    rw [add_comm]
    exact (hd i t k).smul ((P i).deriv t)

theorem combine_good (P : ι → Carrier dom Y S) (a b : ι → C(ℝ × K, ℝ))
    (hd : ∀ i t k, HasDerivAt (fun u => a i (u,k)) (b i (t,k)) t) :
    Good dom S (combine (fun i => (P i).val) a b hd) := by
  intro u hu k
  exact (valid dom).sum_mem fun i _ => (valid dom).smul_mem _ ((P i).property u hu).1

theorem combine_material (P : ι → Carrier dom Y S) (a b : ι → C(ℝ × K, ℝ))
    (hd : ∀ i t k, HasDerivAt (fun u => a i (u,k)) (b i (t,k)) t)
    {u : ℝ} (hu : u ∈ Icc 0 S) (k : K) :
    material Y (combine (fun i => (P i).val) a b hd) (u,k) =
      ∑ i, b i (u,k) • ((P i).val.q u).1 := by
  simp only [material,combine,Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,
    sum_apply,smul_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [((P i).property _ hu).2,smul_neg,add_assoc,neg_add_cancel,add_zero]

def primitive (S : ℝ) (b : C(ℝ × K, ℝ)) : C(ℝ × K, ℝ) :=
  ⟨fun x => ∫ u in S..x.1, b (u,x.2),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x : ℝ × K => fun u => b (u,x.2))
      (b.continuous.comp (continuous_snd.prodMk continuous_fst.snd)) continuous_fst⟩

theorem primitive_deriv (S : ℝ) (b : C(ℝ × K, ℝ)) (t : ℝ) (k : K) :
    HasDerivAt (fun u => primitive S b (u,k)) (b (t,k)) t := by
  have hc : Continuous (fun u : ℝ => b (u,k)) :=
    b.continuous.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable S t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

end Planar.Interior.Passage
