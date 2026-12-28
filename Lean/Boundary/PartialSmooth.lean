module

public import Boundary.Change

/-!
# Continuous coordinate derivatives give a smooth function

Write a small increment as two consecutive coordinate steps. The ordinary
mean value theorem applies on each step. Both intermediate points approach
the base point, so continuity of the two partial derivatives gives the
Fréchet derivative. Iteration yields smoothness in the open set.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Spatial
open Set Filter Metric
open scoped Topology

variable {V : Set Vec}

theorem coordinate_increment {f d : Vec → ℝ} (hf : Continuous f) {i : Fin 2}
    (hd : ∀ x ∈ V, HasDerivAt (fun t : ℝ => f (x + t • unit i)) (d x) 0)
    (x : Vec) (a : ℝ) (hs : ∀ t ∈ Ioo (0:ℝ) 1, x + (t*a) • unit i ∈ V) :
    ∃ t ∈ Ioo (0:ℝ) 1,
      f (x + a • unit i) - f x = d (x + (t*a) • unit i) * a := by
  let g (t : ℝ) := f (x + (t*a) • unit i)
  have hg : Continuous g :=
    hf.comp (continuous_const.add ((continuous_id'.mul continuous_const).smul continuous_const))
  have hg' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (d (x + (t*a) • unit i) * a) t := by
    have h : HasDerivAt (fun s : ℝ => s*a - t*a) a t := by
      simpa using ((hasDerivAt_id' t).mul_const a).sub_const (t*a)
    have h' := (hd _ (hs t ht)).comp_of_eq t h (by simp)
    have he : (fun u : ℝ => f (x + (t*a) • unit i + u • unit i)) ∘
        (fun s : ℝ => s*a - t*a) = g := by
      funext s
      simp [g,add_assoc,← add_smul]
    rwa [he] at h'
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g
    (fun t => d (x + (t*a) • unit i) * a) zero_lt_one hg.continuousOn hg'
  exact ⟨t,ht,by simpa [g] using he.symm⟩

abbrev coordinate (i : Fin 2) : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

theorem partial_hasFDerivAt (ho : IsOpen V) (p : List (Fin 2) → Vec → ℝ)
    (hp : ∀ l, Continuous (p l))
    (hd : ∀ l i, ∀ x ∈ V, HasDerivAt (fun t : ℝ => p l (x + t • unit i)) (p (i :: l) x) 0)
    (l : List (Fin 2)) (x : Vec) (hx : x ∈ V) :
    HasFDerivAt (p l) (p (0::l) x • coordinate 0 + p (1::l) x • coordinate 1) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have he : 0 < ε/2 := half_pos hε
  have hm (i : Fin 2) : ∀ᶠ y in 𝓝 x, |p (i::l) y - p (i::l) x| < ε/2 := by
    simpa only [Metric.mem_ball,Real.dist_eq] using
      ((hp (i::l)).continuousAt (x := x)).tendsto.eventually (ball_mem_nhds _ he)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp
    ((ho.eventually_mem hx).and ((hm 0).and (hm 1)))
  filter_upwards [ball_mem_nhds (0:Vec) (half_pos hr)] with h hh
  have hsmall := mem_ball_zero_iff.mp hh
  let y := x + h 0 • unit 0
  have hstep (i : Fin 2) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖(t*h i) • unit i‖ < r/2 := by
    rw [norm_smul,norm_mul,show ‖unit i‖ = 1 by simp [unit],mul_one,
      Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      ((PiLp.norm_apply_le h i).trans_lt hsmall)
  have h₀ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : dist (x + (t*h 0) • unit 0) x < r := by
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (hstep 0 t (Ioo_subset_Icc_self ht)).trans (half_lt_self hr)
  have h₁ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : dist (y + (t*h 1) • unit 1) x < r := by
    have ha : ‖h 0 • unit 0‖ < r/2 := by simpa using hstep 0 1 ⟨zero_le_one,le_rfl⟩
    rw [dist_eq_norm,show y = x + h 0 • unit 0 from rfl,add_assoc,add_sub_cancel_left]
    exact (norm_add_le _ _).trans_lt
      ((add_lt_add ha (hstep 1 t (Ioo_subset_Icc_self ht))).trans_eq (add_halves r))
  obtain ⟨s,hs,hs'⟩ := coordinate_increment (hp l) (hd l 0) x (h 0)
    (fun t ht => (hr' (h₀ t ht)).1)
  obtain ⟨t,ht,ht'⟩ := coordinate_increment (hp l) (hd l 1) y (h 1)
    (fun t ht => (hr' (h₁ t ht)).1)
  have hxy : y + h 1 • unit 1 = x + h := by
    unfold y
    rw [add_assoc]
    congr 1
    ext i
    fin_cases i <;> simp [unit]
  rw [hxy] at ht'
  change p l y - p l x = _ at hs'
  change ‖p l (x + h) - p l x - (p (0::l) x * h 0 + p (1::l) x * h 1)‖ ≤ ε * ‖h‖
  rw [show p l (x + h) - p l x - (p (0::l) x * h 0 + p (1::l) x * h 1) =
      (p (0::l) (x + (s*h 0) • unit 0) - p (0::l) x) * h 0 +
      (p (1::l) (y + (t*h 1) • unit 1) - p (1::l) x) * h 1 by
    rw [sub_mul,sub_mul,← hs',← ht']
    ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  have ha := (hr' (h₀ s hs)).2.1
  have hb := (hr' (h₁ t ht)).2.2
  have bound (i : Fin 2) {b : ℝ} (hb : |b| < ε/2) : |b| * |h i| ≤ ε/2 * ‖h‖ :=
    mul_le_mul hb.le (by simpa using PiLp.norm_apply_le h i) (abs_nonneg _) he.le
  exact (add_le_add (bound 0 ha) (bound 1 hb)).trans_eq (by ring)

theorem partial_fderiv (ho : IsOpen V) (p : List (Fin 2) → Vec → ℝ)
    (hp : ∀ l, Continuous (p l))
    (hd : ∀ l i, ∀ x ∈ V, HasDerivAt (fun t : ℝ => p l (x + t • unit i)) (p (i :: l) x) 0)
    (l : List (Fin 2)) (i : Fin 2) (x : Vec) (hx : x ∈ V) :
    fderiv ℝ (p l) x (unit i) = p (i :: l) x := by
  rw [(partial_hasFDerivAt ho p hp hd l x hx).fderiv]
  fin_cases i <;> simp [coordinate,unit]

theorem partial_smooth (ho : IsOpen V) (p : List (Fin 2) → Vec → ℝ)
    (hp : ∀ l, Continuous (p l))
    (hd : ∀ l i, ∀ x ∈ V, HasDerivAt (fun t : ℝ => p l (x + t • unit i)) (p (i :: l) x) 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (p []) V := by
  have h (n : ℕ) (l : List (Fin 2)) : ContDiffOn ℝ n (p l) V := by
    induction n generalizing l with
    | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using (hp l).continuousOn (s := V)
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
      have hd' := partial_hasFDerivAt ho p hp hd l
      refine ⟨fun x hx => (hd' x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
      exact (((ih (0::l)).smul (contDiffOn_const (c := coordinate 0))).add
        ((ih (1::l)).smul (contDiffOn_const (c := coordinate 1)))).congr
          (fun x hx => (hd' x hx).fderiv)
  exact contDiffOn_infty.mpr fun n => h n []

end LocalizedBoundary.Spatial
