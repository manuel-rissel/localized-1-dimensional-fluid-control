module

public import SingleControl.Frenet

/-! # The Frenet equations in the physical inlet chart -/
@[expose] public noncomputable section
namespace SingleControl.Rigidity
open Set LocalizedBoundary.Spatial Planar.ArcControl
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} (c : Arcs Ω Γ) {s : ℝ}

def inlet : Arc := ⟨c.ξ,fun t => c.n t 0,fun t => c.n t 1⟩

theorem unit_inlet (hs : s ∈ Ioo 0 c.L) :
    (inlet c).nx s ^ 2 + (inlet c).ny s ^ 2 = 1 := by
  obtain ⟨ρ,_,_,hn,_,he⟩ := c.normal s (Or.inl (Ioo_subset_Icc_self hs))
  have he' : ‖c.n s‖ = 1 := by
    rw [he,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have h₂ : ‖c.n s‖ ^ 2 = 1 := by rw [he',one_pow]
  simpa [inlet,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two] using h₂

def curvature (A : Arc) (s : ℝ) := A.nx s * deriv A.ny s - A.ny s * deriv A.nx s

theorem frenet_inlet : Frenet (inlet c) (curvature (inlet c)) (Ioo 0 c.L) := by
  have hx (s : ℝ) : DifferentiableAt ℝ (inlet c).nx s := by
    let L : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
    change DifferentiableAt ℝ (L ∘ c.n) s
    exact L.differentiableAt.comp s (c.regular.differentiable (by simp) s)
  have hy (s : ℝ) : DifferentiableAt ℝ (inlet c).ny s := by
    let L : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
    change DifferentiableAt ℝ (L ∘ c.n) s
    exact L.differentiableAt.comp s (c.regular.differentiable (by simp) s)
  have hdot (s : ℝ) (hs : s ∈ Ioo 0 c.L) :
      (inlet c).nx s * deriv (inlet c).nx s + (inlet c).ny s * deriv (inlet c).ny s = 0 := by
    have hd := (((hx s).hasDerivAt.pow 2).add ((hy s).hasDerivAt.pow 2))
    have he : HasDerivAt (fun _ : ℝ => (1:ℝ)) _ s :=
      hd.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hs).mono fun _ ht =>
        (unit_inlet c ht).symm)
    have hm := he.unique (hasDerivAt_const s (1:ℝ))
    norm_num at hm
    linarith
  refine ⟨fun _ hs => unit_inlet c hs,?_,?_,?_,?_⟩
  · intro s hs
    have he := congrArg (fun v : Vec => v 0) (c.oriented s (Or.inl (Ioo_subset_Icc_self hs)))
    have he' : (deriv c.ξ s).1 = -(inlet c).ny s := by
      simpa [vector,inlet] using he
    rw [← he']
    exact (c.smooth.differentiable (by simp) s).hasDerivAt.fst
  · intro s hs
    have he := congrArg (fun v : Vec => v 1) (c.oriented s (Or.inl (Ioo_subset_Icc_self hs)))
    have he' : (deriv c.ξ s).2 = (inlet c).nx s := by
      simpa [vector,inlet] using he
    rw [← he']
    exact (c.smooth.differentiable (by simp) s).hasDerivAt.snd
  · intro s hs
    convert (hx s).hasDerivAt using 1
    unfold curvature
    linear_combination deriv (inlet c).nx s * unit_inlet c hs - (inlet c).nx s * hdot s hs
  · intro s hs
    convert (hy s).hasDerivAt using 1
    unfold curvature
    linear_combination deriv (inlet c).ny s * unit_inlet c hs - (inlet c).ny s * hdot s hs

def Arc.shift (A : Arc) (d : ℝ) : Arc :=
  ⟨fun s => A.point (s+d),fun s => A.nx (s+d),fun s => A.ny (s+d)⟩

theorem Frenet.shift {A : Arc} {κ : ℝ → ℝ} {J K : Set ℝ} {d : ℝ}
    (h : Frenet A κ J) (hs : ∀ t ∈ K, t + d ∈ J) :
    Frenet (A.shift d) (fun t => κ (t+d)) K := by
  have aux {f : ℝ → ℝ} {v t : ℝ} (hf : HasDerivAt f v (t+d)) :
      HasDerivAt (fun s => f (s+d)) v t := by
    simpa only [Function.comp_def,mul_one] using
      hf.comp t ((hasDerivAt_id' t).add_const d)
  exact ⟨fun _ ht => h.unit _ (hs _ ht),fun _ ht => aux (h.dx _ (hs _ ht)),
    fun _ ht => aux (h.dy _ (hs _ ht)),fun _ ht => aux (h.dnx _ (hs _ ht)),
    fun _ ht => aux (h.dny _ (hs _ ht))⟩

theorem arc_rigidity {l r d : ℝ} (hlr : l < r)
    (hI : Ioo l r ⊆ Ioo 0 c.L) (hD : ∀ s ∈ Ioo l r, s + d ∈ Ioo 0 c.L)
    (hk : ∀ s ∈ Ioo l r, curvature (inlet c) (s+d) = curvature (inlet c) s) :
    ∃ R : Rigid, ∀ s ∈ Ioo l r, R.act (c.ξ s) = c.ξ (s+d) ∧
      R.linear ((inlet c).normal s) = (inlet c).normal (s+d) := by
  have h₁ : Frenet (inlet c) (curvature (inlet c)) (Ioo l r) :=
    ⟨fun _ h => (frenet_inlet c).unit _ (hI h),fun _ h => (frenet_inlet c).dx _ (hI h),
     fun _ h => (frenet_inlet c).dy _ (hI h),fun _ h => (frenet_inlet c).dnx _ (hI h),
     fun _ h => (frenet_inlet c).dny _ (hI h)⟩
  have h₂ := (frenet_inlet c).shift hD
  have h₃ : Frenet ((inlet c).shift d) (curvature (inlet c)) (Ioo l r) := by
    refine ⟨h₂.unit,h₂.dx,h₂.dy,?_,?_⟩
    · intro s hs
      rw [← hk s hs]
      exact h₂.dnx s hs
    · intro s hs
      rw [← hk s hs]
      exact h₂.dny s hs
  exact frenet_rigidity isOpen_Ioo isPreconnected_Ioo (nonempty_Ioo.mpr hlr) h₁ h₃

end SingleControl.Rigidity
