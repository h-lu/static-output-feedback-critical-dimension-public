module

public import Solution.Specialize

/-! # Regular evaluation commutes with matrix operations and conjugate reflection -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
open Bridge

@[expose] def MatSpec {m n : ℕ} (f : RPoly →+* ℂ) (M : Mat RF m n) (A : Mat ℂ m n) :=
  ∀ i j, SpecVal f (M i j) (A i j)

namespace MatSpec
variable {n s : ℕ} {A B : Mat RF n n} {M N : Mat ℂ n n} {f : RPoly →+* ℂ}

theorem same (h : MatSpec f A M) (g : MatSpec f B N) (e : A = B) : M = N :=
  Matrix.ext fun i j => (h i j).eq (g i j) (congrFun (congrFun e i) j)

theorem one (f : RPoly →+* ℂ) : MatSpec f (1 : Mat RF n n) 1 := by
  intro i j
  simp only [Matrix.one_apply]
  split_ifs
  · exact SpecVal.one f
  exact SpecVal.zero f

theorem add (h : MatSpec f A M) (g : MatSpec f B N) : MatSpec f (A+B) (M+N) :=
  fun i j => (h i j).add (g i j)

theorem sub (h : MatSpec f A M) (g : MatSpec f B N) : MatSpec f (A-B) (M-N) :=
  fun i j => (h i j).sub (g i j)

theorem neg (h : MatSpec f A M) : MatSpec f (-A) (-M) :=
  fun i j => (h i j).neg

theorem smul {x : RF} {z : ℂ} (h : MatSpec f A M) (g : SpecVal f x z) :
    MatSpec f (x • A) (z • M) := fun i j => g.mul (h i j)

theorem mul (h : MatSpec f A M) (g : MatSpec f B N) : MatSpec f (A*B) (M*N) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact SpecVal.sum fun k _ => (h i k).mul (g k j)

theorem det (h : MatSpec f A M) : SpecVal f A.det M.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  apply SpecVal.sum
  intro σ _
  apply SpecVal.mul _ (SpecVal.prod (fun i _ => h _ i))
  simpa only [map_intCast] using SpecVal.poly f (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : RPoly)

theorem norm (h : MatSpec f A M) :
    MatSpec f (normMat A) (M^2 + f X • M - 1) := by
  rw [normMat,sq,sq]
  exact ((h.mul h).add (h.smul (SpecVal.poly f X))).sub (one _)

theorem flip {y : ℝ} (h : MatSpec (axisHom y) A M) :
    MatSpec (axisHom y) (A.map flipHom) (M.map star) :=
  fun i j => (h i j).flip

theorem submat (h : MatSpec f A M) (I J : Fin s → Fin n) :
    MatSpec f (A.submatrix I J) (M.submatrix I J) := fun i j => h (I i) (J j)

end MatSpec

theorem sg_spec (y : ℝ) (i : ℕ) : SpecVal (axisHom y) (sg i) (sign i) := by
  have he : axisHom y (C (sign i)) = (sign i : ℂ) := eval₂_C _ _
  rw [← he]
  exact SpecVal.real _ _

theorem spec_twist {y : ℝ} {x : RF} {a : ℂ} (h : SpecVal (axisHom y) x a) (j : ℕ) :
    ∃ b, SpecVal (axisHom y) (twist (-1) 0 j x) b := by
  induction j with
  | zero => rw [twist_zero (by norm_num : (-1:ℝ) ≠ 0)];exact ⟨_,h⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    rw [← twist_succ (by norm_num : (-1:ℝ) ≠ 0),reflect_twist]
    exact ⟨_,hb.flip⟩

theorem quot_spec {y : ℝ} {w : RPoly} (hw : axisHom y w ≠ 0) (p : ℕ → RPoly) (n : ℕ) :
    ∃ M, MatSpec (axisHom y) (bigH n (-1) 0 (quotGraph w p)) M := by
  have hv (i j : Fin n) :
      ∃ z, SpecVal (axisHom y) (bigH n (-1) 0 (quotGraph w p) i j) z := by
    rw [H_apply]
    have ha : ∃ z, SpecVal (axisHom y) (anti n (quotGraph w p).b (-1) 0 i.val j.val) z := by
      rw [anti]
      split_ifs
      · exact spec_twist (a := axisHom y (p (i.val+j.val)) / axisHom y w)
          ⟨_,_,hw,rfl,rfl⟩ i.val
      exact ⟨_,SpecVal.zero _⟩
    obtain ⟨z,hz⟩ := ha
    split_ifs
    · exact ⟨_,((sg_spec _ _).mul hz).add (SpecVal.poly _ X)⟩
    exact ⟨_,((sg_spec _ _).mul hz).add (SpecVal.zero _)⟩
  choose M hm using hv
  exact ⟨Matrix.of M,hm⟩

end CriticalFeedback.Dilation
