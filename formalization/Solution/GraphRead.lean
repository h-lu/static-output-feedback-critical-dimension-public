module

public import Solution.WindowDet

/-! # Reading the graph frame in reverse order on the second list -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation
open Bridge

variable {n : ℕ} {d : Size} {l : Block}

@[expose] def revFrom (i : ℕ) (x : Fin n) : Fin n :=
  ⟨if x.val < i then x.val else n-1-(x.val-i),by split <;> omega⟩

theorem revFrom_val (i : ℕ) (x : Fin n) :
    (revFrom i x).val = if x.val < i then x.val else n-1-(x.val-i) := rfl

@[expose] def revPermFrom (n i : ℕ) : Equiv.Perm (Fin n) where
  toFun := revFrom i
  invFun := revFrom i
  left_inv := by intro x;apply Fin.ext;simp only [revFrom_val];split_ifs <;> omega
  right_inv := by intro x;apply Fin.ext;simp only [revFrom_val];split_ifs <;> omega

theorem read_back (d : Size) (l : Block) (q c : ℝ) (G : Graph) (x y : Fin d.m)
    (k : ℕ) (hk : k ≤ x.val) :
    readAt d (graphFrame d l q c G) false (d.m-1-x.val+k) (revFrom l.i y) =
      if l.i ≤ y.val ∧ y.val+k = x.val then 1 else 0 := by
  have := d.room
  rw [readAt,dite_eq_left (by omega),graph_bot]
  simp only [revFrom_val]
  split_ifs <;> first | exact map_one _ | exact map_zero _ | omega

theorem read_corrections (d : Size) (l : Block) (q c : ℝ) (G : Graph) (x y : Fin d.m) :
    (∑ s ∈ range (x.val/2), readAt d (graphFrame d l q c G) false
      (d.m-1-x.val+2*(s+1)) (revFrom l.i y)) =
      if l.i ≤ y.val ∧ y.val < x.val ∧ (x.val-y.val)%2 = 0 then 1 else 0 := by
  split_ifs with h
  · let k := (x.val-y.val)/2-1
    have hk : k < x.val/2 := by unfold k;omega
    rw [sum_eq_single_of_mem k (mem_range.mpr hk),read_back d l q c G x y _ (by omega),
      ite_eq_left (by unfold k;omega)]
    intro s hs hs'
    rw [mem_range] at hs
    rw [read_back d l q c G x y _ (by omega),ite_eq_right (by unfold k at *;omega)]
  apply sum_eq_zero
  intro s hs
  rw [mem_range] at hs
  rw [read_back d l q c G x y _ (by omega),ite_eq_right (by omega)]

@[expose] def orient (i : ℕ) (x : Fin n) := if x.val < i then (1 : ℝ) else sign x.val

@[expose] def arranged (d : Size) (l : Block) (q c : ℝ) (G : Graph) : Mat RF d.m d.m :=
  Matrix.of fun x y => algebraMap ℝ RF (orient l.i x) *
    readMat d (graphFrame d l q c G) x (revFrom l.i y)

theorem arranged_det (d : Size) (l : Block) (q c : ℝ) (G : Graph) :
    ∃ a : ℝ, (arranged d l q c G).det =
      algebraMap ℝ RF a * (readMat d (graphFrame d l q c G)).det := by
  let M := readMat d (graphFrame d l q c G)
  let σ := revPermFrom d.m l.i
  exact ⟨(∏ x : Fin d.m, orient l.i x) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ),by
    change (Matrix.of fun x y => algebraMap ℝ RF (orient l.i x) *
      M.submatrix id σ x y).det = _
    rw [det_mul_column,det_permute',map_mul,map_prod,map_intCast,mul_assoc]⟩

theorem arranged_apply (d : Size) (l : Block) (q c : ℝ) (G : Graph) (x y : Fin d.m) :
    arranged d l q c G x y =
      algebraMap ℝ RF (orient l.i x) * coverHom
        (graphFrame d l q c G (slot true ⟨x.val,x.isLt.trans_le d.room⟩) (revFrom l.i y))
      + (if l.i ≤ y.val ∧ y.val = x.val then t else 0)
      + (if l.i ≤ y.val ∧ y.val < x.val ∧ (x.val-y.val)%2 = 0 then cover else 0) := by
  simp only [arranged,of_apply,readMat,read_corrections]
  rw [← Nat.add_zero (d.m-1-x.val),read_back d l q c G x y _ (Nat.zero_le _)]
  rw [readAt,dite_eq_left (x.isLt.trans_le d.room),mul_add,← mul_assoc _ (algebraMap _ _ _)]
  rw [orient]
  split_ifs <;> first | omega | simp only [map_one,one_mul,mul_zero,mul_one,zero_add,add_zero,
    ← map_mul,sign_sq]

end CriticalFeedback.Dilation
