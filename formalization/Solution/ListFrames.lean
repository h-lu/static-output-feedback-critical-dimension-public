module

public import Solution.ListColumns

/-! # Exact frames and the determinant on the double cover -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
variable {d : Size} {m n a b N : ℕ}

theorem frame_split (Y : Mat ℝ N m) (A : Mat ℝ a m) (B : Mat ℝ b m)
    (e : Fin a ⊕ Fin b ≃ Fin N) (ha : ∀ i j, Y (e (.inl i)) j = A i j)
    (hb : ∀ i j, Y (e (.inr i)) j = B i j) :
    Frame Y ↔ ∀ v, A *ᵥ v = 0 → B *ᵥ v = 0 → v = 0 := by
  have he (v : Fin m → ℝ) : Y *ᵥ v = 0 ↔ A *ᵥ v = 0 ∧ B *ᵥ v = 0 := by
    have h (i) : (Y *ᵥ v) (e (.inl i)) = (A *ᵥ v) i := by simp [mulVec,dotProduct,ha]
    have k (j) : (Y *ᵥ v) (e (.inr j)) = (B *ᵥ v) j := by simp [mulVec,dotProduct,hb]
    constructor
    · intro hz
      exact ⟨funext fun i => by rw [← h,hz];rfl,funext fun j => by rw [← k,hz];rfl⟩
    · rintro ⟨hu,hv⟩
      funext i
      obtain ⟨i,rfl⟩ := e.surjective i
      cases i <;> simp [h,k,hu,hv]
  rw [frame_iff_injective]
  change Function.Injective Y.toLin' ↔ _
  rw [injective_iff_map_eq_zero]
  simp only [toLin'_apply,he,and_imp]

theorem frame_split_stack (A : Mat ℝ a m) (B : Mat ℝ b m) :
    Frame (stack A B) ↔ ∀ v, A *ᵥ v = 0 → B *ᵥ v = 0 → v = 0 :=
  frame_split _ _ _ finSumFinEquiv (by intro i j; simp [stack]) (by intro i j; simp [stack])

theorem combination_zero (A : Mat ℝ (n+1) m) (v : Fin m → ℝ) :
    A *ᵥ v = 0 ↔ ∑ j, C (v j) * column A j = 0 := by
  let f := ∑ j, C (v j) * column A j
  have h (i : Fin (n+1)) : f.coeff i.val = (A *ᵥ v) i := by
    simp [f,coeff_column,mulVec,dotProduct,mul_comm]
  refine ⟨fun hz => ?_,fun he => funext fun i => (h i).symm.trans (by
    change f = 0 at he;rw [he,coeff_zero];rfl)⟩
  have hd : f.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _
    (fun j _ => (natDegree_C_mul_le _ _).trans (col_degree _ _))
  change f = 0
  ext i
  by_cases hi : i ≤ n
  · exact (h ⟨i,by omega⟩).trans (by rw [hz,coeff_zero];rfl)
  rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_zero]

theorem translate_ker (A : Mat ℝ (n+1) m) (v : Fin m → ℝ) (c : ℝ)
    (F : Vec m) (he : ∀ j, F j = (column A j).comp (X-C c)) :
    gradeV n F ∧ (coefficients n F *ᵥ v = 0 ↔ A *ᵥ v = 0) := by
  have hd : gradeV n F := gradeV_nat.mpr fun j => by
    rw [he,translate_degree];exact col_degree _ _
  refine ⟨hd,?_⟩
  rw [combination_zero,combination_zero,← (translated_injective c).eq_iff
    (a := ∑ j, C (v j) * column A j) (b := 0)]
  simp only [sum_comp,mul_comp,C_comp,zero_comp,col_coefficients F hd,he]

theorem frame_paired (h : d.valid) (c : ℝ) (Y : BasisMat ℝ d.m d.p) :
    Frame Y ↔ paired d.D d.dG (fromColumns d c Y) := by
  have hF (v) := translate_ker _ v c _ (from_F h c Y)
  have hG (v) := translate_ker _ v c _ (from_G h c Y)
  rw [frame_split Y (firstRows h Y) (secondRows h Y) (coordSplit h) (fun _ _ => rfl)
      (fun _ _ => rfl),paired,frame_split_stack]
  simp only [(hF 0).1,(hG 0).1, (hF _).2,(hG _).2,true_and]

@[expose] def pullHom := eval₂RingHom (algebraMap ℝ RF) cover

theorem entry_sum {ι : Type} [Fintype ι] (q c ε : ℝ) (i : ℕ) (x : ι → ℝ) (f : ι → RPoly) :
    pull (entry q c ε i (∑ j, C (x j) * f j)) =
      ∑ j, pull (entry q c ε i (f j)) * algebraMap ℝ RF (x j) := by
  change pullHom (entry _ _ _ _ _) = _
  simp only [← entryOp_apply,← smul_eq_C_mul,map_sum,map_smul]
  simp only [smul_eq_C_mul,map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show pullHom (C (x j)) = algebraMap ℝ RF (x j) from eval₂_C _ _,mul_comm]
  rfl

theorem row_sum {ι : Type} [Fintype ι] (q c ε : ℝ) (i : Fin m)
    (x : ι → ℝ) (f g : ι → RPoly) :
    rowValue m q c ε i (∑ j, C (x j) * f j) (∑ j, C (x j) * g j) =
      ∑ j, rowValue m q c ε i (f j) (g j) * algebraMap ℝ RF (x j) := by
  simp only [rowValue,entry_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range _)]
  simp only [add_mul,Finset.sum_mul,Finset.sum_add_distrib,mul_assoc,mul_add,Finset.mul_sum]

theorem response_scaled (q c₀ c ε : ℝ) (Y : BasisMat ℝ d.m d.p) :
    Bridge.scaled (d.L - d.a : ℕ) (matrix d c₀ q c ε) Y =
      response d q c ε (fromColumns d c₀ Y) := by
  let f (j : Fin d.N) : RPoly := if j.val ≤ d.D then (X-C c₀)^j.val else 0
  let g (j : Fin d.N) : RPoly := if d.D < j.val then (X-C c₀)^(j.val - (d.D+1)) else 0
  unfold Bridge.scaled ratDet response
  rw [zpow_natCast]
  congr 2
  ext i j
  rw [of_apply,Matrix.mul_apply]
  have he := row_sum q c ε i (fun k => Y k j) f g
  simp only [f,g,mul_ite,mul_zero] at he
  exact he.symm

theorem frameCoordinates : FrameCoordinates := by
  intro d h c₀ q c ε
  exact ⟨input_exists h c₀,fun Y => ⟨frame_paired h _ _,response_scaled _ _ _ _ _⟩⟩

end CriticalFeedback.Dilation

