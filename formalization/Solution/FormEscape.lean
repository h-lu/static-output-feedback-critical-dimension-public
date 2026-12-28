module

public import Solution.SharpScale
public import Support.Insertion

/-! # Normalization of a sequence of forms and passage to actual divided samples -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n k π : ℕ} {M : ℕ → Form n} {A : Form n} {U : Vec n}

@[simp] theorem normM_zero : normM (0 : Form n) = 0 := by simp [normM]

theorem coeffNorm_le_normM (A : Form n) (i j : Fin n) : coeffNorm (A i j) ≤ normM A := by
  apply le_of_sq_le_sq _ (normM_nonneg _)
  rw [normM_sq]
  apply (single_le_sum (f := fun j => coeffNorm (A i j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans
  exact single_le_sum (f := fun i => ∑ j, coeffNorm (A i j)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)

theorem compact_form {B : ℝ} (hg : ∀ i, gradeM k (M i)) (h : ∀ i, normM (M i) ≤ B) :
    ∃ (φ : ℕ → ℕ) (A : Form n), StrictMono φ ∧ mlim k (fun i => M (φ i)) A :=
  mlim_compact hg fun j l => ⟨B,Eventually.of_forall fun i => (coeffNorm_le_normM _ j l).trans (h i)⟩

theorem escape_form (hg : ∀ i, gradeM k (M i)) (h : ¬∃ B : ℝ, 0 < B ∧ ∀ i, normM (M i) ≤ B) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ) (A : Form n), StrictMono φ ∧ Tendsto c atTop (𝓝 0) ∧
      mlim k (fun i => scaleM (C (c i)) (M (φ i))) A ∧ normM A = 1 := by
  obtain ⟨ψ,hψ,ht,hp⟩ := escape_real h
  let c i := (normM (M (ψ i)))⁻¹
  have he (i) : normM (scaleM (C (c i)) (M (ψ i))) = 1 := by
    rw [normM_scale,abs_of_pos (inv_pos.mpr (hp i)),inv_mul_cancel₀ (hp i).ne']
  obtain ⟨ρ,A,hρ,hA⟩ := compact_form (fun i => (hg _).scale _) (fun i => (he i).le)
  refine ⟨_,c ∘ ρ,A,hψ.comp hρ,ht.inv_tendsto_atTop.comp hρ.tendsto_atTop,hA,?_⟩
  exact tendsto_nhds_unique hA.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (he _).symm))

theorem mpart_scale (π : ℕ) (c : ℝ) (A : Form n) :
    mpart π (scaleM (C c) A) = scaleM (C c) (mpart π A) := by
  ext i j : 1
  simp only [mpart,Matrix.map_apply,scaleM,parity]
  split <;> simp

theorem wedgeZero.reflect_of_part (h : wedgeZero (dil (-1) U) A)
    (hp : π = 0 ∨ π = 1) (hz : mpart (1-π) A = 0) : wedgeZero U A := by
  have he := parts_form A
  rcases hp with rfl|rfl
  · rw [Nat.sub_zero] at hz
    rw [hz,sqM_zero,scaleM_zero_form,add_zero] at he
    rw [he] at h ⊢
    exact h.reflect_square
  rw [Nat.sub_self] at hz
  rw [hz,sqM_zero,zero_add] at he
  rw [he] at h ⊢
  exact (h.cancel X_ne_zero).reflect_square.scale _

namespace Move
variable {d : Size} {γ : ℝ} {q c e : ℕ → ℝ} {x : ℕ → Sample (layout d)}
  {a : ℕ → FirstData (layout d)} {z : SecondData (layout d)} {T : Form (layout d).n}

@[expose] def sampleMW (s : Lists) (q : ℝ) (x : Sample s) :=
  scaleM (C (δ q)⁻¹) (MW s q x)

theorem NearM.scale {A B : Form n} {ε : ℝ} (h : NearM ε A B) (c : ℝ) :
    NearM (|c| * ε) (scaleM (C c) A) (scaleM (C c) B) := by
  intro i j r
  simp only [scaleM,Matrix.map_apply,coeff_C_mul,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j r) (abs_nonneg _)

theorem along.transferMW (h : along d γ false q a z) (hd : d.valid) (hm : d.moving)
    (he : Tendsto e atTop (𝓝 0)) (hx : ∀ i, Tracks d γ (q i) false (a i) (e i) (x i))
    (hc : Tendsto c atTop (𝓝 0))
    (ht : mlim (layout d).w₀ (fun i => scaleM (C (c i)) (dividedMW (q i) (a i))) T) :
    mlim (layout d).w₀ (fun i => scaleM (C (c i)) (sampleMW (layout d) (q i) (x i))) T := by
  have hε := hc.abs.mul he
  rw [mul_zero] at hε
  exact form_transfer hε (fun i => (hx i).fullW.scale _) ht (fun i =>
    (((hx i).sample.form_grades (valid hd hm) (h.2.1 i).valid).2.scale _).scale _)

end Move
end CriticalFeedback.Dilation
