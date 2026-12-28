module

public import Solution.SymbolAction

/-! # Operations on converging rows and deleted forms -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback
variable {d e : ℕ} {u v : ℕ → RPoly} {U V : RPoly} {a : ℕ → ℝ} {b : ℝ}

theorem Converges.raise (h : Converges atTop d u U) (hd : d ≤ e) : PolyLimit e u U :=
  ⟨h.1.trans hd,h.2.1.mono fun _ hi => hi.trans hd,h.coeffs⟩

theorem Converges.scaled (h : Converges atTop d u U) (ha : Tendsto a atTop (𝓝 b)) :
    PolyLimit d (fun i => C (a i)*u i) (C b*U) :=
  (h.coeffs.C_mul ha).in_grade (h.2.1.mono fun _ hi => (natDegree_C_mul_le _ _).trans hi)

theorem Converges.sub (h : Converges atTop d u U) (k : PolyLimit e v V) :
    PolyLimit (max d e) (fun i => u i-v i) (U-V) :=
  (h.coeffs.sub k.coeffs).in_grade ((h.2.1.and k.2.1).mono fun _ hi =>
    (natDegree_sub_le _ _).trans (max_le_max hi.1 hi.2))

theorem Converges.add (h : Converges atTop d u U) (k : PolyLimit e v V) :
    PolyLimit (max d e) (fun i => u i+v i) (U+V) :=
  (h.coeffs.add k.coeffs).in_grade ((h.2.1.and k.2.1).mono fun _ hi =>
    (natDegree_add_le _ _).trans (max_le_max hi.1 hi.2))

theorem Converges.constant (U : RPoly) : PolyLimit U.natDegree (fun _ => U) U :=
  ⟨le_rfl,Eventually.of_forall fun _ => le_rfl,CoeffTendsto.const _ _⟩

namespace Dilation
variable {n : ℕ} {x y : ℕ → Vec n} {X₀ Y₀ : Vec n}
  {M N : ℕ → Form n} {A B : Form n}

theorem vlim.raise (h : vlim d x X₀) (hd : d ≤ e) : vlim e x X₀ :=
  fun i => (h i).raise hd

theorem vlim.scaled (h : vlim d x X₀) (ha : Tendsto a atTop (𝓝 b)) :
    vlim d (fun i => scaleV (C (a i)) (x i)) (scaleV (C b) X₀) :=
  fun i => (h i).scaled ha

theorem vlim.mul (h : vlim d x X₀) (hu : PolyLimit e u U) :
    vlim (e+d) (fun i => scaleV (u i) (x i)) (scaleV U X₀) :=
  fun i => hu.prod (h i)

theorem vlim.add (h : vlim d x X₀) (k : vlim e y Y₀) :
    vlim (max d e) (fun i => x i+y i) (X₀+Y₀) := fun i => (h i).add (k i)

theorem vlim.congr (h : vlim d x X₀) (he : ∀ i, x i = y i) : vlim d y X₀ :=
  (funext he : x = y) ▸ h

theorem vlim.unique (h : vlim d x X₀) (k : vlim e y Y₀) (he : ∀ i, x i = y i) : X₀ = Y₀ :=
  funext fun j => (h j).coeffs.unique (k j).coeffs
    (Eventually.of_forall fun i => congrFun (he i) j)

theorem mlim.grade (h : mlim d M A) : gradeM d A :=
  fun i j => grade_nat.mpr (h i j).1

theorem mlim.raise (h : mlim d M A) (hd : d ≤ e) : mlim e M A :=
  fun i j => (h i j).raise hd

theorem mlim.along {φ : ℕ → ℕ} (h : mlim d M A) (hφ : StrictMono φ) :
    mlim d (fun i => M (φ i)) A := fun j k => (h j k).along hφ.tendsto_atTop

theorem mlim.scaled (h : mlim d M A) (ha : Tendsto a atTop (𝓝 b)) :
    mlim d (fun i => scaleM (C (a i)) (M i)) (scaleM (C b) A) :=
  fun i j => (h i j).scaled ha

theorem mlim.mul (h : mlim d M A) (hu : PolyLimit e u U) :
    mlim (e+d) (fun i => scaleM (u i) (M i)) (scaleM U A) :=
  fun i j => hu.prod (h i j)

theorem mlim.sub (h : mlim d M A) (k : mlim e N B) :
    mlim (max d e) (fun i => M i-N i) (A-B) := fun i j => (h i j).sub (k i j)

theorem mlim.add (h : mlim d M A) (k : mlim e N B) :
    mlim (max d e) (fun i => M i+N i) (A+B) := fun i j => (h i j).add (k i j)

theorem mlim.square (h : mlim d M A) :
    mlim (d*2) (fun i => sqM (M i)) (sqM A) :=
  fun i j => (vlim.square (fun k => h i k) j)

theorem mlim.part (h : mlim d M A) (π : ℕ) :
    mlim (d/2) (fun i => mpart π (M i)) (mpart π A) :=
  fun i j => vlim.part (fun k => h i k) π j

theorem mlim.unique (h : mlim d M A) (k : mlim e N B) (he : ∀ i, M i = N i) : A = B :=
  Matrix.ext fun i j => (h i j).coeffs.unique (k i j).coeffs
    (Eventually.of_forall fun n => congrArg (fun T : Form _ => T i j) (he n))

theorem mlim.congr (h : mlim d M A) (he : ∀ i, M i = N i) : mlim d N A :=
  (funext he : M = N) ▸ h

theorem normM_nonneg (A : Form n) : 0 ≤ normM A := Real.sqrt_nonneg _

theorem normM_sq (A : Form n) : normM A ^ 2 = ∑ i, ∑ j, coeffNorm (A i j)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem normM_scale (c : ℝ) (A : Form n) : normM (scaleM (C c) A) = |c| * normM A := by
  apply (sq_eq_sq₀ (normM_nonneg _) (mul_nonneg (abs_nonneg _) (normM_nonneg _))).mp
  simp only [normM_sq,mul_pow,scaleM,map_apply,coeffNorm_scale,mul_sum]

theorem mlim.norm (h : mlim d M A) : Tendsto (fun i => normM (M i)) atTop (𝓝 (normM A)) :=
  (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    (Converges.coeffNorm (h j k)).pow 2).sqrt

theorem gradeM.part (h : gradeM d A) (π : ℕ) : gradeM (↑(d/2:ℕ)) (mpart π A) :=
  fun i j => gradeV.part (fun k => h i k) π j

theorem gradeM.scale {k : ℤ} (h : gradeM k A) (c : ℝ) :
    gradeM k (scaleM (C c) A) := fun i j => (h i j).scale c

end Dilation
end CriticalFeedback
