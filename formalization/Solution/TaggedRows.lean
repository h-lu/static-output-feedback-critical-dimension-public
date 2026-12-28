module

public import Solution.Reduction
public import Support.Adjacent

/-!
# Selecting distinct indices with extra constant rows

A tag records which of the two coefficient lists supplies a row. The
multipliers may depend on the row and on the selected coefficient index.
-/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n a b k l : ℕ} {Y F : Vec n} {H : Generators n}

@[expose] def indexedRow (d : ℕ) (F Y : Vec n) : Prop :=
  ∃ z : ℕ → ℝ, ∀ j, Y j = ∑ r ∈ range (d+1), C (z r) * X^r * C ((F j).coeff r)

theorem dilate_expansion (q : ℝ) {p : RPoly} (hp : p.natDegree ≤ a) :
    dilate q p = ∑ r ∈ range (a+1), C (q^r) * X^r * C (p.coeff r) := by
  have he := congrArg (fun f : RPoly => f.comp (C q * X))
    (p.as_sum_range_C_mul_X_pow' (n := a+1) (by omega))
  simp only [Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow] at he
  exact he.trans (sum_congr rfl (fun _ _ => mul_comm _ _))

theorem indexedRow.dil (hF : gradeV a F) (q : ℝ) : indexedRow a F (dil q F) :=
  ⟨fun r => q^r, fun j => dilate_expansion q (gradeV_nat.mp hF j)⟩

theorem indexedRow.step (hF : gradeV a F) (q : ℝ) (i : ℕ) :
    indexedRow a F (step q F i) := indexedRow.dil hF _

theorem indexedRow.const (h : gradeV 0 Y) : indexedRow 0 Y Y := by
  simpa [Dilation.dil,Function.comp_def,dilate] using indexedRow.dil (a := 0) (F := Y) h 1

theorem indexedRow.single (Y : Vec n) (k : ℕ) (hk : k ≤ a) :
    indexedRow a Y (scaleV (X^k) (constV (vCoeff Y k))) := by
  refine ⟨fun r => if r = k then 1 else 0,fun j => ?_⟩
  simp [scaleV,constV,vCoeff,ite_mul,show k < a+1 by omega]

@[expose] def tagged (a b : ℕ) (H : Generators n) (p : Option Bool) (Y : Vec n) : Prop :=
  match p with
  | some true => indexedRow a H.F Y
  | some false => indexedRow b H.G Y
  | none => gradeV 0 Y

@[expose] def tagDegree (a b : ℕ) (p : Option Bool) : ℕ :=
  match p with
  | some true => a
  | some false => b
  | none => 0

@[expose] def tagRow (H : Generators n) (p : Option Bool) (Y : Vec n) : Vec n :=
  match p with
  | some true => H.F
  | some false => H.G
  | none => Y

theorem tagged.row {p : Option Bool} (h : tagged a b H p Y) :
    indexedRow (tagDegree a b p) (tagRow H p Y) Y := by
  rcases p with _|(_|_)
  · exact indexedRow.const h
  · exact h
  · exact h

@[expose] def group (t : Fin n → Option Bool) (p : Bool) :=
  univ.filter fun i => t i = some p

@[simp] theorem mem_group {t : Fin n → Option Bool} {p : Bool} {i : Fin n} :
    i ∈ group t p ↔ t i = some p := by simp [group]

theorem group_bounds {M : Form n} {t : Fin n → Option Bool} {u : Fin n → ℕ}
    (hk : #(group t true) = k) (hl : #(group t false) = l)
    (hu : ∀ i, u i ≤ tagDegree a b (t i))
    (hne : (Matrix.of fun i j => ((tagRow H (t i) (M i)) j).coeff (u i)).det ≠ 0) :
    ν k l ≤ ∑ i, u i ∧ (∑ i, u i) + ν k l ≤ k*a+l*b ∧
      ((∑ i, u i) + ν k l = k*a+l*b →
        (∑ i ∈ group t false, u i) + l.choose 2 = l*b) := by
  have hinj (p : Bool) : Set.InjOn u (group t p) := by
    apply distinct_indices (t := fun i r j => ((tagRow H (t i) (M i)) j).coeff r) hne
    intro i hi j hj
    rw [mem_group.mp hi,mem_group.mp hj]
    cases p <;> rfl
  have he : ∑ i ∈ group t true, u i + ∑ i ∈ group t false, u i = ∑ i, u i := by
    rw [group,group,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hi := hu i
    rcases e : t i with _|(_|_) <;> simp [e,tagDegree] at hi ⊢
    exact hi.symm
  have hf := upper_indices _ _ (n := a) (hinj true)
    (fun i hi => by simpa [mem_group.mp hi,tagDegree] using hu i)
  have hg := upper_indices _ _ (n := b) (hinj false)
    (fun i hi => by simpa [mem_group.mp hi,tagDegree] using hu i)
  subst k l
  rw [ν,← he]
  exact ⟨Nat.add_le_add (lower_indices _ _ (hinj true)).1 (lower_indices _ _ (hinj false)).1,
    by omega,by omega⟩

theorem rowExpansion (M W : Form n) (D : Fin n → ℕ) (z : Fin n → ℕ → ℝ)
    (h : ∀ i j, M i j = ∑ r ∈ range (D i+1), C (z i r) * X^r * C ((W i j).coeff r)) :
    M.det = ∑ u ∈ Fintype.piFinset (fun i => range (D i+1)),
      X^(∑ i, u i) * (C (∏ i, z i (u i)) *
        C ((Matrix.of fun i j => (W i j).coeff (u i)).det)) := by
  rw [show M = Matrix.of (fun i j => ∑ r ∈ range (D i+1),
    C (z i r) * X^r * C ((W i j).coeff r)) from Matrix.ext h]
  refine (scalar_expansion (fun i => range (D i+1)) (fun i r => C (z i r)*X^r)
    (fun i r j => (W i j).coeff r)).trans (sum_congr rfl fun u _ => ?_)
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,map_prod,mul_comm _ (X^_),mul_assoc]

theorem tagged.det {M : Form n} {t : Fin n → Option Bool}
    (hk : #(group t true) = k) (hl : #(group t false) = l)
    (h : ∀ i, tagged a b H (t i) (M i)) :
    X^(ν k l) ∣ M.det ∧ grade (((k*a+l*b:ℕ):ℤ) - ν k l) M.det := by
  choose z hz using fun i => (h i).row
  let W : Form n := Matrix.of fun i => tagRow H (t i) (M i)
  let D := fun i => tagDegree a b (t i)
  rw [rowExpansion M W D z hz]
  constructor
  · apply Finset.dvd_sum
    intro u hu
    by_cases hn : (Matrix.of fun i j => (W i j).coeff (u i)).det = 0
    · simp [hn]
    have hle := (group_bounds (H := H) (a := a) (b := b) (M := M) hk hl (u := u)
      (fun i => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hu i))) hn).1
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _
  · apply grade.sum
    intro u hu
    by_cases hn : (Matrix.of fun i j => (W i j).coeff (u i)).det = 0
    · exact Or.inl (by rw [hn,map_zero,mul_zero,mul_zero])
    have hle := (group_bounds (H := H) (a := a) (b := b) (M := M) hk hl (u := u)
      (fun i => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hu i))) hn).2.1
    apply grade.mono (k := ((∑ i, u i : ℕ):ℤ)+(0+0)) _ (by omega)
    exact (grade.mul (Or.inr (by rw [natDegree_X_pow])) ((grade.const _).mul (grade.const _)))

end CriticalFeedback.Dilation
