module

public import Solution.CoverGrades

/-! # Signed prefix contribution, including the row reversal on the second list -/

public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {m k l : ℕ} {d : Size}

theorem sign_reverse (l : ℕ) :
    Equiv.Perm.sign (Fin.revPerm (n := l)) = (-1 : ℤˣ)^l.choose 2 := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio,← sum_fin_val,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  rw [← Fin.card_Iio j,← prod_const]
  apply prod_congr rfl
  intro i hi
  have := mem_Iio.mp hi
  have := Fin.val_rev i
  have := Fin.val_rev j
  rw [Fin.revPerm_apply,Fin.revPerm_apply,ite_eq_right (by omega)]

@[expose] def reverseTail (k l : ℕ) : Equiv.Perm (Fin (k+l)) :=
  finSumFinEquiv.permCongr ((Equiv.refl (Fin k)).sumCongr Fin.revPerm)

theorem reverseTail_sign (k l : ℕ) :
    Equiv.Perm.sign (reverseTail k l) = (-1 : ℤˣ)^l.choose 2 := by
  rw [reverseTail,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr,
    Equiv.Perm.sign_refl,one_mul,sign_reverse]

@[expose] def prefixChoice (k : ℕ) : Selection m :=
  fun i => if i.val < k then none else some 0

theorem prefix_first (h : k+l=m) : firstCount (prefixChoice (m := m) k) = k := by
  subst m
  rw [firstCount,Fin.sum_univ_add]
  simp [prefixChoice]

theorem prefix_cost (m k : ℕ) : corrections (prefixChoice (m := m) k) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i.val < k <;> simp [prefixChoice,h]

theorem prefix_factor (h : k+l=m) :
    factorTotal (prefixChoice (m := m) k) = sign (l*k+l.choose 2) := by
  subst m
  rw [factorTotal,Fin.prod_univ_add]
  simp [factor,prefixChoice,sign,prod_pow_eq_pow_sum,sum_add_distrib,sum_fin_val]

theorem prefix_selected (q c ε : ℝ) (H : Generators (k+l)) :
    let z := prefixChoice (m := k+l) k
    selected q c ε H (takes z) (orders z) =
      (selected q c ε H (initial k) (catIndices (Fin.val : Fin k → ℕ)
        (Fin.val : Fin l → ℕ))).submatrix (reverseTail k l) id := by
  dsimp only
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i => simp [selected,reverseTail,Equiv.permCongr_apply,prefixChoice,takes,orders,
      baseIndex,increments,initial,catIndices,rowAt]
  | inr i =>
    have he : k+l-1-(k+i.val) = l-(i.val+1) := by omega
    simp [selected,reverseTail,Equiv.permCongr_apply,prefixChoice,takes,orders,
      baseIndex,increments,initial,catIndices,rowAt,he,show 0 < l by omega]

theorem prefix_weighted (h : k+l=m) (q c ε : ℝ) (H : Generators m) :
    weighted q c ε H (prefixChoice k) =
      C (sign (k*l)) * listMinor q c ε H (Fin.val : Fin k → ℕ) (Fin.val : Fin l → ℕ) := by
  subst m
  rw [weighted,prefix_cost,pow_zero,mul_one,prefix_factor rfl,prefix_selected,
    det_permute,reverseTail_sign,list_as_selected rfl,← mul_assoc]
  congr 1
  rw [sign,sign,pow_add,mul_comm l k,map_mul,mul_assoc]
  have he : ((↑((-1:ℤˣ)^l.choose 2) : ℤ) : RPoly) = (-1:RPoly)^l.choose 2 := by
    change ((Units.coeHom ℤ ((-1:ℤˣ)^l.choose 2) : ℤ) : RPoly) = _
    rw [map_pow,Int.cast_pow]
    simp
  rw [he]
  have hh : C ((-1 : ℝ)^l.choose 2) * ((-1:RPoly)^l.choose 2) = 1 := by
    rw [map_pow,map_neg,map_one,← mul_pow,neg_mul_neg,one_mul,one_pow]
  rw [hh,mul_one]

theorem top_coefficient (hd : d.valid) (q c ε : ℝ) {H : Generators d.m}
    (hf : gradeV d.D H.F) (hg : gradeV d.dG H.G) :
    (termPoly d q c ε H (topSelection d)).coeff d.n =
      sign (d.a*(d.m-d.a)) *
        (listMinor q c ε H (Fin.val : Fin d.a → ℕ) (Fin.val : Fin (d.m-d.a) → ℕ)).coeff d.L := by
  have hlt : d.a ≤ d.m := by unfold Size.m;omega
  have he := Nat.add_sub_of_le hlt
  have h₁ : firstCount (topSelection d) = d.a := prefix_first he
  have h₂ : corrections (topSelection d) = 0 := prefix_cost _ _
  have h₃ := shift_total (topSelection d)
  have ha := (dimensions d hd).2.2.2.2.1
  have hb : weightDegree d (topSelection d) = d.L + d.e := by
    rw [weightDegree]
    unfold Size.m at *
    omega
  have hu := (sides hd (topSelection d)).2.2.2.1
  have hl := (sides hd (topSelection d)).2.1
  have hn := hd.n_eq
  have hg' : (weighted q c ε H (topSelection d)).natDegree ≤ d.L :=
    grade_nat.mp ((weighted_grade q c ε hd hf hg _).mono (by omega))
  rw [termPoly,show d.n = weightDegree d (topSelection d) + d.L by omega,
    coeff_cleared hg' (by omega)]
  exact (congrArg (fun p : RPoly => p.coeff d.L) (prefix_weighted he q c ε H)).trans
    (coeff_C_mul _)

theorem topPrefix : TopPrefix := by
  intro d hd q c ε H hf hg
  refine ⟨termPoly d q c ε H,fun z => (term_estimates q c ε hd hf hg z).1,?_,
    fun z => (term_estimates q c ε hd hf hg z).2,top_coefficient hd q c ε hf hg⟩
  rw [response_expansion,map_sum]
  exact Finset.sum_congr rfl fun z _ => (term_estimates q c ε hd hf hg z).1.symm

end CriticalFeedback.Dilation

