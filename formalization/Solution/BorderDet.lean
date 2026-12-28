module

public import Solution.ResidueControl

/-! # Elimination in a matrix with two final rows and one distinguished column -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {n : ℕ}

@[expose] def lastIndex (hn : 0 < n) : Fin n := ⟨n-1,by omega⟩

theorem det_replace (B : Mat ℝ n n) (j : Fin n) (c : Fin n → ℝ) :
    (B.updateRow j (c ᵥ* B)).det = c j * B.det := by
  have he : c ᵥ* B = ∑ i, c i • B i := by
    funext i
    simp [vecMul,dotProduct]
  rw [he,det_updateRow_sum,smul_eq_mul]

theorem det_eliminate_zero (A : Mat ℝ (n+1) (n+1)) (c : Fin n → ℝ) :
    (A.updateCol 0 (fun i => A i 0 - ∑ j, A i j.succ * c j)).det = A.det := by
  have he := det_updateCol_sum A 0 (Fin.cons 1 (-c))
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.neg_apply,smul_eq_mul,
    one_mul,neg_mul,sum_neg_distrib,← sub_eq_add_neg,mul_comm (c _)] at he
  exact he

theorem two_terms {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (i j : ι) (hij : i ≠ j) (h : ∀ t, t ≠ i → t ≠ j → f t = 0) :
    ∑ u, f u = f i + f j := by
  rw [← Finset.sum_subset (subset_univ ({i,j} : Finset ι)) (fun u _ hu => by
    simp only [mem_insert,mem_singleton,not_or] at hu;exact h u hu.1 hu.2)]
  simp [hij]

theorem det_border (hn : 0 < n) (B : Mat ℝ n n) (hB : B.det ≠ 0)
    (A : Mat ℝ (n+1) (n+1)) (v a b : Fin n → ℝ)
    (h₀ : ∀ i : Fin n, i.val+1 < n → A i.castSucc 0 = v i)
    (h : ∀ i : Fin n, i.val+1 < n → ∀ j : Fin n, A i.castSucc j.succ = B i j)
    (ha : ∀ j : Fin n, A (lastIndex hn).castSucc j.succ = (a ᵥ* B) j)
    (hb : ∀ j : Fin n, A (Fin.last n) j.succ = (b ᵥ* B) j) :
    let k := lastIndex hn
    A.det = (-1)^n * B.det * (a k * (A (Fin.last n) 0 - b ⬝ᵥ v) -
      b k * (A k.castSucc 0 - a ⬝ᵥ v)) := by
  let k := lastIndex hn
  let p := k.castSucc
  let t := Fin.last n
  have hk : k.val = n-1 := rfl
  have hpt : p ≠ t := Fin.castSucc_ne_last k
  let c := B⁻¹ *ᵥ v
  have hc : B *ᵥ c = v := by
    rw [show c = _ from rfl,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),one_mulVec]
  let D := A.updateCol 0 (fun i => A i 0 - ∑ j, A i j.succ*c j)
  have hd : D.det = A.det := det_eliminate_zero _ _
  have hz (i : Fin n) (hi : i.val+1 < n) : D i.castSucc 0 = 0 := by
    simp only [D,updateCol_self,h₀ i hi,h i hi]
    exact sub_eq_zero.mpr (congrFun hc i).symm
  have hp : D p 0 = A p 0 - a ⬝ᵥ v := by
    simp only [D,p,updateCol_self,ha,k]
    rw [← hc,dotProduct_mulVec]
    rfl
  have ht : D t 0 = A t 0 - b ⬝ᵥ v := by
    simp only [D,t,updateCol_self,hb]
    rw [← hc,dotProduct_mulVec]
    rfl
  have hs (i : Fin (n+1)) (j : Fin n) : D i j.succ = A i j.succ := by
    simp [D]
  have h₁ : D.submatrix p.succAbove (0 : Fin (n+1)).succAbove = B.updateRow k (b ᵥ* B) := by
    ext i j
    rw [submatrix_apply,Fin.zero_succAbove,hs,updateRow_apply]
    split
    next he =>
      subst i
      rw [Fin.succAbove_of_le_castSucc _ _ (show p ≤ k.castSucc from le_rfl),
        show k.succ = t by apply Fin.ext;change k.val+1=n;omega]
      exact hb j
    next he =>
      have hi : i.val+1 < n := by omega
      rw [Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc < p from
        Fin.castSucc_lt_castSucc_iff.mpr (by omega))]
      exact h i hi j
  have h₂ : D.submatrix t.succAbove (0 : Fin (n+1)).succAbove = B.updateRow k (a ᵥ* B) := by
    ext i j
    rw [submatrix_apply,Fin.zero_succAbove,show t.succAbove = Fin.castSucc from Fin.succAbove_last,
      hs,updateRow_apply]
    split
    next he => subst i;exact ha j
    next he => exact h i (by omega) j
  dsimp only
  rw [← hd,det_succ_column D 0,two_terms _ p t hpt,h₁,h₂,det_replace,det_replace,hp,ht]
  · have he : (-1:ℝ)^p.val = -(-1)^n := by
      change (-1:ℝ)^k.val = _
      conv_rhs => rw [show n = k.val+1 by omega,pow_succ]
      ring
    simp only [Fin.val_zero,add_zero,he,show t.val=n from rfl]
    unfold p t k
    ring
  intro i hip hit
  obtain ⟨j,rfl⟩ : ∃ j : Fin n, j.castSucc = i := by
    have hi : i.val ≠ n := fun he => hit (Fin.ext he)
    exact ⟨⟨i.val,by omega⟩,rfl⟩
  have hj : j ≠ k := fun he => hip (congrArg Fin.castSucc he)
  rw [hz j (by omega),mul_zero,zero_mul]

end CriticalFeedback.Dilation.Move
