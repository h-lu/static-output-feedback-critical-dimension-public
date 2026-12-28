module

public import Solution.Cofactor

/-! # Polynomial representatives of rational determinants -/

public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
open Bridge

theorem φ_degree (q c : ℝ) (j : ℕ) : (φ q c j).natDegree ≤ 1 :=
  natDegree_add_le _ _ |>.trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le))

theorem grade.twist {k : ℤ} {f : RPoly} (h : grade k f) (q c : ℝ) (j : ℕ) :
    grade k (f.comp (φ q c j)) := by
  rcases h with rfl|h
  · exact Or.inl (by simp)
  right
  rw [natDegree_comp]
  have := Nat.mul_le_mul_left f.natDegree (φ_degree q c j)
  omega

@[expose] def RGrade (k : ℤ) (z : RF) := ∃ p : RPoly, grade k p ∧ embed p = z

namespace RGrade
variable {k l : ℤ} {x y : RF} {ι : Type}

theorem iff {n : ℕ} : RGrade n x ↔ ∃ p : RPoly, p.natDegree ≤ n ∧ embed p = x := by
  simp only [RGrade,grade_nat]

theorem mono (h : RGrade k x) (hle : k ≤ l) : RGrade l x := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p,hp.mono hle,rfl⟩

theorem zero (k : ℤ) : RGrade k 0 := ⟨0,Or.inl rfl,map_zero _⟩
theorem one : RGrade 0 1 := ⟨1,Or.inr (by simp),map_one _⟩
theorem const (a : ℝ) : RGrade 0 (algebraMap ℝ RF a) := ⟨C a,grade.const a,embed_C _⟩
theorem var : RGrade 1 t := ⟨X,Or.inr (by simp),rfl⟩

theorem add (h : RGrade k x) (g : RGrade k y) : RGrade k (x+y) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨r,hr,rfl⟩ := g
  exact ⟨_,hp.add hr,map_add _ _ _⟩

theorem mul (h : RGrade k x) (g : RGrade l y) : RGrade (k+l) (x*y) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨r,hr,rfl⟩ := g
  exact ⟨_,hp.mul hr,map_mul _ _ _⟩

theorem scale (h : RGrade k x) (a : ℝ) : RGrade k (algebraMap ℝ RF a * x) :=
  ((const a).mul h).mono (zero_add k).le

theorem neg (h : RGrade k x) : RGrade k (-x) := by
  simpa only [map_neg,map_one,neg_one_mul] using h.scale (-1)

theorem sub (h : RGrade k x) (g : RGrade k y) : RGrade k (x-y) :=
  by rw [sub_eq_add_neg];exact h.add g.neg

theorem sum {s : Finset ι} {u : ι → RF} (h : ∀ i ∈ s, RGrade k (u i)) :
    RGrade k (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact zero _
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prod {s : Finset ι} {u : ι → RF} {b : ι → ℤ} (h : ∀ i ∈ s, RGrade (b i) (u i)) :
    RGrade (∑ i ∈ s, b i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty];exact one
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem pow (h : RGrade k x) (n : ℕ) : RGrade (n*k) (x^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact ih.mul h

theorem twisted_grade {q : ℝ} (h : RGrade k x) (hq : q ≠ 0) (c : ℝ) (j : ℕ) :
    RGrade k (twisted hq c j x) := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨_,hp.twist q c j,(twisted_embed hq _ _ _).symm⟩

theorem strip {a : ℝ} (ha : a ≠ 0) (h : RGrade k (algebraMap ℝ RF a * x)) : RGrade k x := by
  have he := h.scale a⁻¹
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul] at he

theorem perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : RGrade k
    ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : RF) * x)) : RGrade k x := by
  apply strip (sign_cast_ne_zero (R := ℝ) σ)
  rwa [map_intCast]

end RGrade

end CriticalFeedback.Dilation
