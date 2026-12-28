module
public import SingleControl.ForceFloorLimits

/-! # Endpoint functions on all admissible amplitudes, initial data and forces -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open Planar.ArcControl
variable {c : Arcs Ω Γ}

abbrev Loads (Ω : Set Plane) (T : ℝ) :=
  {F : ℝ → H Ω // MemLp F 2 (volume.restrict (Ioo 0 T))}

abbrev Inputs (T : ℝ) := {α : ℝ → ℝ // Planar.Interior.Pulse T α}

def silent (T : ℝ) : Inputs T := ⟨0,contDiff_const,HasCompactSupport.zero,by simp⟩

def calm (Ω : Set Plane) (T : ℝ) : Loads Ω T := ⟨0,memLp_const (0 : H Ω)⟩

def plus (F G : Loads Ω T) : Loads Ω T := ⟨F.val + G.val,F.property.add G.property⟩

theorem calm_plus (F : Loads Ω T) : plus (calm Ω T) F = F :=
  Subtype.ext (zero_add F.val)

def loadNorm (F : Loads Ω T) := ‖F.property.toLp F.val‖

theorem load_sq (F : Loads Ω T) : loadNorm F ^ 2 = Reset.cost F.val 0 T := by
  rw [loadNorm,Lp.norm_sq_eq_integral_norm_sq,Reset.cost]
  apply integral_congr_ae
  filter_upwards [F.property.coeFn_toLp] with t ht using by rw [ht]

theorem load_mem (F : Loads Ω T) : MemLp F.val 2 τ := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact F.property

def Pulse.load (P : Pulse Ω ν T) (R : ℝ) : Loads Ω T :=
  ⟨P.force R,(P.force_mem R).mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)⟩

theorem Pulse.load_norm (P : Pulse Ω ν T) (dom : Domain Ω Γ) (hν : 0 < ν) {R : ℝ}
    (hR : 0 < R) : loadNorm (P.load R) = R := by
  have h : loadNorm (P.load R) ^ 2 = R^2 := (load_sq _).trans (P.force_cost dom hν R)
  exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp h

abbrev Response (Ω : Set Plane) (T : ℝ) := Inputs T → Solenoidal Ω → Loads Ω T → X Ω

def IsWall (p : Densities c) (ν : ℝ) (S : Response Ω T) : Prop :=
  ∀ α x F y, Wall.Ends p p.u ν T x.val F.val α.val y ↔ y = S α x F

def IsInterior (W : H Ω) (ν : ℝ) (S : Response Ω T) : Prop :=
  ∀ α x F y, Interior.Solves Ω ν T x.val (fun t => F.val t + α.val t • W) y ↔ y = S α x F

theorem wall_response (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (p : Densities c) :
    ∃ S : Response Ω T, IsWall p ν S := by
  choose S hs using fun (α : Inputs T) (x : Solenoidal Ω) (F : Loads Ω T) =>
    wall_exists dom hν hT p x.property (load_mem F) α.property
  exact ⟨S,fun α x F y => ⟨fun hy => wall_unique dom hν hT.le (load_mem F) hy (hs α x F),
    fun he => he.symm ▸ hs α x F⟩⟩

theorem interior_response (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (p : Densities c) (W : H Ω) : ∃ S : Response Ω T, IsInterior W ν S := by
  have hf (α : Inputs T) (F : Loads Ω T) := Planar.Interior.load_mem α.property (load_mem F) W
  choose S hs using fun (α : Inputs T) (x : Solenoidal Ω) (F : Loads Ω T) =>
    free_exists dom hν hT x.property (hf α F)
  exact ⟨S,fun α x F y => ⟨fun hy => wall_unique dom hν hT.le (hf α F)
    (free_wall p p.u hy) (free_wall p p.u (hs α x F)),fun he => he.symm ▸ hs α x F⟩⟩

def Increase (ν R : ℝ) (S : Response Ω T) (f : ℕ → Loads Ω T) : Prop :=
  ∀ α x F, Limits ν R (S α x F) (fun n => S α x (plus F (f n)))

def FreeAtRest (p : Densities c) (ν : ℝ) (S : Response Ω T) : Prop :=
  ∀ F, Wall.Ends p p.u ν T 0 F.val 0 (S (silent T) 0 F)

theorem IsWall.increase {S : Response Ω T} {p : Densities c} (h : IsWall p ν S)
    (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (L : Series Ω ν T) (R : ℝ) :
    Increase ν R S (fun n => (L.P n).load R) := by
  intro α x F
  exact L.wall dom hν hT (load_mem F) R α.property ((h α x F _).mpr rfl)
    (fun n => (h α x (plus F ((L.P n).load R)) _).mpr rfl)

theorem IsInterior.increase {S : Response Ω T} {W : H Ω} (h : IsInterior W ν S)
    (dom : Domain Ω Γ) (p : Densities c) (hν : 0 < ν) (hT : 0 < T) (L : Series Ω ν T) (R : ℝ) :
    Increase ν R S (fun n => (L.P n).load R) := by
  intro α x F
  exact L.interior dom p hν hT (load_mem F) R α.property W ((h α x F _).mpr rfl)
    (fun n => (h α x (plus F ((L.P n).load R)) _).mpr rfl)

theorem IsWall.at_rest {S : Response Ω T} {p : Densities c} (h : IsWall p ν S) :
    FreeAtRest p ν S := fun F => (h (silent T) 0 F _).mpr rfl

theorem IsInterior.at_rest {S : Response Ω T} {W : H Ω} (h : IsInterior W ν S)
    (p : Densities c) : FreeAtRest p ν S := by
  intro F
  apply free_wall
  have he : (fun t => F.val t + (silent T).val t • W) = F.val := by
    funext t
    simp [silent]
  have hf := (h (silent T) 0 F _).mpr rfl
  rw [he] at hf
  exact hf

end SingleControl.ForceFloor
