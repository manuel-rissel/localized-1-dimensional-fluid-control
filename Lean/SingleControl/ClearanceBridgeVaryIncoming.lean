module
public import SingleControl.ClearanceBridge

/-! # Uniform vorticity layers for intervals of positive passage sizes -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

variable {Ω Γ : Set Plane} {b ν σ δ r : ℝ} {F : ℝ → H Ω} {x : X Ω}
local notation "μ" => volume.restrict Ω

variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {D : Drift Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω}


variable {m : Plane → ℝ} {Y : Extension.Flow (closure Ω) m}

/-- A single small physical duration works on every compact interval
of passage sizes. Only a positive lower bound enters this step. -/
theorem incoming (hy : Realizes l r Y) (hν : 0 < ν) {r₀ : ℝ} (h₀ : 0 < r₀) (B : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ σ ≥ r₀, ∀ {b : ℝ} {F : ℝ → H Ω} {x : X Ω}
      (s : Forward l ν r σ b δ F x),
      s.graphBound → 0 ≤ b-δ*1 → MemLp F 2 (volume.restrict (Icc 0 b)) →
      ‖curl Ω x‖^2 + Cut.tail ν b δ F ≤ B →
      ∃ (D : Drift Ω) (z : ℝ → Scalar Ω) (G : ℝ → H Ω) (e : ℝ → ℝ),
        Represents s D ∧ WeakDirichlet ν b 1 δ F D z G ∧ z 0 = curl Ω x ∧
        Passage w.mean.dom Y (lifted l r) σ (δ*ν) D (injected s z) e := by
  obtain ⟨C,hC⟩ := old_bound w.mean.dom hν B
  have h₁ : Tendsto (fun δ : ℝ => Real.sqrt δ * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).mul_const C
  have h₂ : Tendsto (fun δ : ℝ => δ * ν) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).mul_const ν
  have hp : 0 < r₀^4 := by positivity
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,h₁.eventually (gt_mem_nhds hp),
    h₂.eventually (gt_mem_nhds hp)] with δ hδ hε hκ
  intro σ hs b F x s hg hb hf hB
  have hσ := h₀.trans_le hs
  have hu' := pow_le_pow_left₀ h₀.le hs 4
  have hf' := fastTime_memLp hδ.1 zero_le_one hb le_rfl hf
  obtain ⟨G,hm,he⟩ := hg
  obtain ⟨M,hM,hE⟩ := l.motion_multiplier (continuous_zero : Continuous (0 : ℝ → ℝ))
    (signal_smooth r σ b δ).continuous hm he
  obtain ⟨D,hD,hd⟩ := drift_pullback s hδ.1 zero_lt_one M hM hE
  obtain ⟨z,H,hz,hi⟩ := w.mean.dom.drift_solution hν zero_lt_one hδ.1 F hf' D hD
    (hd.mono fun _ ht => ht.1) (curl Ω x)
  have hrep : Represents s D := hd.mono fun _ ht => ht.2
  obtain ⟨u,hu,hcost⟩ := hC hδ.1 hδ.2.le hb hf hz (by rwa [hi])
  exact ⟨D,z,H,_,hrep,hz,hi,mul_pos hδ.1 hν,(hκ.le.trans hu'),
    injected_path s ⟨G,hm,he⟩ hσ hδ.1 hb hf hrep hz,injected_zero s hδ.1 hi,
    split_near s hy hσ hδ.1 hrep hu,fun t ht => (hcost t ht).trans (hε.le.trans hu')⟩

omit pa in
theorem downward {P : ℝ → Prop} (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), P t) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t ∈ Ioc 0 s, P t := by
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  filter_upwards [Ioo_mem_nhdsGT hb] with s hs
  exact fun _ ht => h ⟨ht.1,ht.2.trans_lt hs.2⟩

variable {A U : Set Plane} {ρ g : Plane → ℝ}

theorem uniform_precision (hy : Realizes l r Y) (hν : 0 < ν)
    (hA : A ⊆ frontier Ω) (hne : A.Nonempty) (ho : IsOpen U) (hu : frontier Ω ∩ U ⊆ A)
    (ha : closure (frontier Ω ∩ Function.support (lifted l r)) ⊆ U)
    (hρ : Injection.Depth Ω ρ)
    (hon : ∀ x ∈ frontier Ω, lifted l r x ≠ 0 → 0 < Reversal.speed ρ Y.Z x)
    (hg : ContDiff ℝ ∞ g) (hl : ∀ x ∈ Ω, planarLap g x = 0)
    (hw : EqOn g (weight (Reversal.speed ρ Y.Z) (lifted l r)) (frontier Ω))
    {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : ℝ in 𝓝[>] 0, ∀ r₀ > 0, ∀ ζ > 0, ∀ B : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ σ ∈ Icc r₀ S, ∀ b ≥ δ, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 b)) →
      ∀ x : X Ω, (∃ s : Forward l ν r σ b δ F x, s.graphBound) ∧
        (‖curl Ω x‖^2 + Cut.tail ν b δ F ≤ B →
        ∀ s : Forward l ν r σ b δ F x, s.graphBound →
        ∃ (D : Drift Ω) (z : ℝ → Scalar Ω) (G : ℝ → H Ω) (e : ℝ → ℝ),
          Represents s D ∧ WeakDirichlet ν b 1 δ F D z G ∧ z 0 = curl Ω x ∧
          Passage w.mean.dom Y (lifted l r) σ (δ*ν) D (injected s z) e ∧
          ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ y ∂μ, d ≤ Metric.infDist y A →
            |total s t y - z t y| ≤ ζ ∧
            dist (curlVelocity w.mean.dom (injected s z t) y)
              ((-(σ^2 * moment t)) • turn (gradient g y)) ≤ σ^2*ε) := by
  have hsm : ContDiff ℝ ∞ (lifted l r) := contDiff_const.mul l.scalar.smooth
  obtain ⟨M,hM,hm⟩ := passage_limit Y w.mean.dom hA hne ho hu ha hρ hsm hon hg hl hw hd
  filter_upwards [self_mem_nhdsWithin,downward (hm ε hε)] with S _ hS
  intro r₀ h₀ ζ hζ B
  have ht : Tendsto (fun δ : ℝ => ν * (M*(δ*ν)/r₀^3)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((h.mul_const ν).const_mul M).div_const (r₀^3)).const_mul ν
  filter_upwards [self_mem_nhdsWithin,incoming hy hν h₀ B,ht.eventually (gt_mem_nhds hζ)]
    with δ hδ hr hsmall
  intro σ hs b hb F hf x
  have hp := h₀.trans_le hs.1
  have hδ' : 0 < δ := hδ
  refine ⟨forward_exists l hν r σ hδ' hb x hf,?_⟩
  intro hB s hsg
  obtain ⟨D,z,G,e,hm',hz,hi,hp'⟩ := hr σ hs.1 s hsg (by simpa) hf hB
  refine ⟨D,z,G,e,hm',hz,hi,hp',?_⟩
  intro t ht'
  filter_upwards [hS σ ⟨hp,hs.2⟩ hp' t ht',Lp.coeFn_add ((σ/δ) • injected s z t) (z t),
    Lp.coeFn_smul (σ/δ) (injected s z t)] with y hx ha' hb'
  intro hdist
  refine ⟨?_,(hx hdist).2⟩
  rw [total_eq s hp hδ' z t,ha',Pi.add_apply,hb',Pi.smul_apply,smul_eq_mul,
    add_sub_cancel_right,abs_mul,abs_of_pos (by positivity : 0 < σ/δ)]
  rw [show σ/δ = ν * (σ/(δ*ν)) by field_simp,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hx hdist).1 hν.le).trans
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (mul_nonneg hM (mul_nonneg hδ'.le hν.le)) (pow_pos h₀ 3)
      (pow_le_pow_left₀ h₀.le hs.1 3)) hν.le).trans hsmall.le)


end SingleControl.ClearanceBridge.Vary
