module

public import Solution.MoveRow
public import Support.Displacement

/-! # Exchanging two blocks of evaluation rows -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {s : Lists} {n k l : ℕ} {q : ℝ}

@[expose] def shiftRows (k : ℕ) (q : ℝ) (H : Generators n) : Form n :=
  Matrix.of fun i j =>
    if i.val < k then step q H.F i.val j else step q H.G (i.val-k) j

theorem shiftRows_eq (k : ℕ) (q : ℝ) (H : Generators n) :
    shiftedDet k q 0 H = (shiftRows k q H).det := by
  simp [shiftedDet,φ,shiftRows,step,dil,dilate]

@[expose] def interchange (H : Generators n) : Generators n := ⟨H.G,H.F⟩

theorem paired.interchange {a b : ℕ} {H : Generators n} (hh : paired a b H) :
    paired b a (interchange H) :=
  ⟨hh.2.1,hh.1,(frame_split_stack _ _).mpr fun v hi hj =>
    (frame_split_stack _ _).mp hh.2.2 v hj hi⟩

@[expose] def blockPerm (h : k+l=n) : Equiv.Perm (Fin n) where
  toFun i := ⟨if i.val < k then l+i.val else i.val-k,by split <;> omega⟩
  invFun i := ⟨if i.val < l then k+i.val else i.val-l,by split <;> omega⟩
  left_inv i := by apply Fin.ext;dsimp;split_ifs <;> omega
  right_inv i := by apply Fin.ext;dsimp;split_ifs <;> omega

theorem prefix_exchange (h : k+l=n) (H : Generators n) (q : ℝ) :
    ∃ z : ℝ, z ≠ 0 ∧ prefixPoly k l q 0 (interchange H) = C z * prefixPoly l k q 0 H := by
  let p := blockPerm h
  have he : shiftRows k q (interchange H) = (shiftRows l q H).submatrix p id := by
    ext i j : 1
    simp only [shiftRows,of_apply,submatrix_apply,id_eq,p,blockPerm,Equiv.coe_fn_mk,interchange]
    split_ifs <;> first | omega | congr 2
    omega
  let z := (↑(Equiv.Perm.sign p) : ℤ)
  have hz : z ≠ 0 := Units.ne_zero _
  refine ⟨z,by exact_mod_cast hz,?_⟩
  rw [prefixPoly,prefixPoly,shiftRows_eq,shiftRows_eq,he,det_permute,
    show ν k l = ν l k by rw [ν,ν,add_comm],← map_intCast (C : ℝ →+* RPoly) (↑(Equiv.Perm.sign p) : ℤ)]
  rw [← smul_eq_C_mul (R := ℝ) (z:ℝ),smul_divByMonic,smul_eq_C_mul]

end CriticalFeedback.Dilation
