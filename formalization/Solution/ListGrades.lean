module

public import Solution.ListExpansion

/-! # Grades of arbitrary minors in the two full lists -/

public section
noncomputable section
open Finset Matrix Polynomial

namespace CriticalFeedback.Dilation

variable {ι : Type} [Fintype ι] {k l a b m : ℕ}

@[expose] def front (f : ι → Bool) : Finset ι := univ.filter fun i => f i
@[expose] def back (f : ι → Bool) : Finset ι := univ.filter fun i => ¬f i

@[simp] theorem mem_front {f : ι → Bool} {i : ι} : i ∈ front f ↔ f i = true := by
  simp [front]
@[simp] theorem mem_back {f : ι → Bool} {i : ι} : i ∈ back f ↔ f i = false := by
  simp [back]

theorem sizes (f : ι → Bool) : (front f).card + (back f).card = Fintype.card ι :=
  (Finset.card_filter_add_card_filter_not _).trans Finset.card_univ

theorem sum_parts {M : Type} [AddCommMonoid M] (f : ι → Bool) (t : ι → M) :
    ∑ i ∈ front f, t i + ∑ i ∈ back f, t i = ∑ i, t i :=
  Finset.sum_filter_add_sum_filter_not univ _ _

theorem upper_both (f : ι → Bool) (u : ι → ℕ)
    (hf : Set.InjOn u (front f)) (hg : Set.InjOn u (back f))
    (hk : (front f).card = k) (hl : (back f).card = l)
    (h : ∀ i, u i ≤ if f i then a else b) :
    (∑ i, u i) + ν k l ≤ k*a+l*b := by
  have hu := upper_indices (front f) u (n := a) hf
    (fun i hi => by simpa [mem_front.mp hi] using h i)
  have hv := upper_indices (back f) u (n := b) hg
    (fun i hi => by simpa [mem_back.mp hi] using h i)
  rw [hk] at hu
  rw [hl] at hv
  rw [← sum_parts f u,ν]
  omega

theorem lower_both (f : ι → Bool) (u : ι → ℕ)
    (hf : Set.InjOn u (front f)) (hg : Set.InjOn u (back f))
    (hk : (front f).card = k) (hl : (back f).card = l) : ν k l ≤ ∑ i, u i := by
  rw [ν,← hk,← hl,← sum_parts f u]
  exact Nat.add_le_add (lower_indices _ _ hf).1 (lower_indices _ _ hg).1

variable (q c ε : ℝ)

theorem entry_high (i k : ℕ) (h : k < i) : entry q c ε i ((X-C c)^k) = 0 := by
  have hk := differenceRule q c 1 k k le_rfl
  simp only [entry,one_pow,map_one,one_mul,tsub_self,pow_zero,mul_one] at hk
  have hz (x : ℝ) : diff q c (C x) = 0 := by simp [diff]
  have hh : (diff q c)^[k+1] ((X-C c)^k) = 0 := by
    rw [Function.iterate_succ_apply',hk,hz]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  rw [entry,hr,Nat.add_comm (k+1),Function.iterate_add_apply,hh,
    show diff q c = ⇑(diffOp q c) from rfl,← pow_apply_eq_iterate,map_zero,mul_zero]

theorem entry_grade (i k : ℕ) : grade ((k:ℤ)-i) (entry q c ε i ((X-C c)^k)) := by
  rcases le_or_gt i k with h | h
  · right
    rw [differenceRule q c ε i k h]
    have hu : (C (ε ^ i * ∏ j ∈ range i, (q ^ (k-j) - 1)) * (X-C c)^(k-i)).natDegree ≤
        k-i := (natDegree_C_mul_le _ _).trans_eq (by rw [natDegree_pow,natDegree_X_sub_C,mul_one])
    omega
  exact Or.inl (entry_high q c ε i k h)

theorem translate_expansion {n : ℕ} (f : RPoly) (hf : f.natDegree ≤ n) :
    f = ∑ r ∈ range (n+1), C ((f.comp (X-C (-c))).coeff r) * (X-C c)^r := by
  have h := (f.comp (X-C (-c))).as_sum_range_C_mul_X_pow'
    (n := n+1) (by rw [translate_degree];omega)
  have he := congrArg (fun g : RPoly => g.comp (X-C c)) h
  have hb : (f.comp (X-C (-c))).comp (X-C c) = f := by simpa using translate_back f (-c)
  simpa only [hb,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp] using he

theorem entry_expansion {n : ℕ} (f : RPoly) (hf : f.natDegree ≤ n) (i : ℕ) :
    entry q c ε i f = ∑ r ∈ range (n+1),
      entry q c ε i ((X-C c)^r) * C ((f.comp (X-C (-c))).coeff r) := by
  have h := congrArg (entryOp q c ε i) (translate_expansion c f hf)
  rw [map_sum] at h
  rw [← entryOp_apply,h]
  apply sum_congr rfl
  intro r _
  rw [← smul_eq_C_mul,map_smul,smul_eq_C_mul,entryOp_apply,mul_comm]

variable {d : Size} {H : Generators d.m}

@[expose] def rowAt (H : Generators m) (b : Bool) : Vec m := if b then H.F else H.G

@[expose] def selected (H : Generators m) (f : Fin m → Bool) (r : Fin m → ℕ) :
    Mat RPoly m m :=
  Matrix.of fun i j => entry q c ε (r i) (rowAt H (f i) j)

theorem source_inj {f : ι → Bool} {u : ι → ℕ} {t : Bool → ℕ → ι → ℝ} [DecidableEq ι]
    (h : (Matrix.of fun i j => t (f i) (u i) j).det ≠ 0) :
    Set.InjOn u (front f) ∧ Set.InjOn u (back f) :=
  ⟨distinct_indices (t := t ∘ f) h (fun i hi j hj => by
    simp only [Function.comp_apply,mem_front.mp hi,mem_front.mp hj]),
   distinct_indices (t := t ∘ f) h (fun i hi j hj => by
    simp only [Function.comp_apply,mem_back.mp hi,mem_back.mp hj])⟩

theorem selected_grade (hd : d.valid) (hf : gradeV d.D H.F) (hg : gradeV d.dG H.G)
    (f : Fin d.m → Bool) (r : Fin d.m → ℕ)
    (hk : (front f).card = k) (hl : (back f).card = l) :
    grade (gradeBound d ((k:ℤ)-d.a) ((∑ i, r i : ℕ) - (ν k l:ℤ)))
      (selected q c ε H f r).det := by
  have hkl : k+l=d.m := by rw [← hk,← hl,sizes,Fintype.card_fin]
  let t (b : Bool) (j : ℕ) (i : Fin d.m) := ((rowAt H b i).comp (X-C (-c))).coeff j
  let D (b : Bool) := if b then d.D else d.dG
  have hh (b : Bool) (j) : (rowAt H b j).natDegree ≤ D b := by
    cases b
    · exact gradeV_nat.mp hg _
    · exact gradeV_nat.mp hf _
  rw [← index_identity hd hkl]
  apply expansion_bound _ (fun i => range (D (f i)+1))
    (fun i a => entry q c ε (r i) ((X-C c)^a)) (t ∘ f)
    _ (fun i j => entry_expansion q c ε _ (hh _ j) _)
  intro u hu hne
  obtain ⟨hu₁,hu₂⟩ := source_inj (t := t) (f := f) hne
  have hle := upper_both (a := d.D) (b := d.dG) f u hu₁ hu₂ hk hl (fun i =>
    Nat.le_of_lt_succ (mem_range.mp (hu i)))
  have hbound := grade.prod univ (fun i => (u i:ℤ) - r i)
    (fun i => entry q c ε (r i) ((X-C c)^(u i))) (fun _ _ => entry_grade _ _ _ _ _)
  apply hbound.mono
  rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_mul,← Nat.cast_mul]
  omega

end CriticalFeedback.Dilation

