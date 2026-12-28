module

public import Solution.BigPi

/-! # Grades and nonvanishing for normalized scalar data -/
public section
noncomputable section
open Polynomial
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation (coeffNorm_zero dilHom_inv dilHom)
variable {a : ℕ} {x : Core} {e : Grades} {lam : ℝ}

theorem Grades.ok.sj (h : e.ok a) (ha : 1 ≤ a) : 2*e.s₀+e.j = e.M a-1 :=
  (indexArithmetic a e ha h).1

theorem Grades.ok.sK (h : e.ok a) (ha : 1 ≤ a) : e.s₀+1+K₀ a = e.g+2*e.M a :=
  (indexArithmetic a e ha h).2.2.2.1

theorem Grades.ok.pR (h : e.ok a) (ha : 1 ≤ a) : e.R + e.j = e.p₀ a+1 :=
  (indexArithmetic a e ha h).2.2.1

theorem Grades.ok.gap_lt (h : e.ok a) (ha : 1 ≤ a) : 2*e.g+4*e.ℓ+4 < K₀ a :=
  (indexArithmetic a e ha h).2.2.2.2.1

theorem Grades.ok.mom (h : e.ok a) (ha : 1 ≤ a) : e.g + e.M a < 10*d a :=
  (indexArithmetic a e ha h).2.2.2.2.2.1

theorem Grades.M_pos (e : Grades) (a : ℕ) : 1 ≤ e.M a := by unfold M;omega

theorem Core.ok.D_bound (hx : x.ok e) (ha : 1 ≤ a) (lam : ℝ) :
    (x.D a lam).natDegree ≤ e.M a := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (Nat.add_le_add ((A_degree_le ha).trans (by omega))
      ((dil_degree _ _).trans hx.1))
  exact natDegree_mul_le.trans (Nat.add_le_add (B_degree ha).le ((dil_degree _ _).trans hx.2.1))

theorem Core.ok.Y_bound (hx : x.ok e) (ha : 1 ≤ a) (lam : ℝ) :
    (x.Y a lam).natDegree ≤ e.M a-1 := by
  rw [Grades.M,show r a+1+e.ℓ-1=r a+e.ℓ by omega]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (Nat.add_le_add ((Q_degree ha).le.trans (Nat.sub_le _ _))
      ((dil_degree _ _).trans hx.1))
  exact natDegree_mul_le.trans (Nat.add_le_add (E_degree ha).le ((dil_degree _ _).trans hx.2.1))

theorem Core.ok.c_bound (hx : x.ok e) : x.c.natDegree ≤ e.g := hx.2.2.2.1
theorem Core.ok.w_bound (hx : x.ok e) : x.w.natDegree ≤ e.j := hx.2.2.2.2.2.1

theorem Core.ok.DY_ne (hx : x.ok e) (ha : 1 ≤ a) (hg : e.ok a) (hl : lam ≠ 0) :
    x.D a lam ≠ 0 ∧ x.Y a lam ≠ 0 := by
  have hd : (dilate lam x.h).natDegree ≤ d a := (dil_degree _ _).trans
    (hx.1.trans (by have := hg.2.1;omega))
  have ht (hp : dilate lam x.h = 0 ∧ dilate lam x.k = 0) : False := by
    have hz (p : RPoly) (h : dilHom lam p = 0) : p = 0 := by rw [← dilHom_inv hl p,h,map_zero]
    have he := hx.2.2.1
    rw [hz _ hp.1,hz _ hp.2,coeffNorm_zero] at he
    norm_num at he
  constructor
  · intro h
    exact ht (AB_inj ha (hd.trans (sizes ha).2.2.2.2.2.2.le)
      (u := 0) (v := 0) (by simp) (by rw [mul_zero,mul_zero,add_zero];exact h))
  exact fun h => ht (EQ_zero ha hd h)

@[expose] def Core.P (x : Core) (a : ℕ) (lam : ℝ) :=
  x.c * x.D a lam * dilate lam⁻¹ (x.D a lam)

theorem Core.ok.P_bound (hx : x.ok e) (ha : 1 ≤ a) (hg : e.ok a) (lam : ℝ) :
    (x.P a lam).natDegree ≤ e.s₀+1+K₀ a := by
  have hd := hx.D_bound ha lam
  rw [hg.sK ha,two_mul,← add_assoc]
  exact natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add hx.c_bound hd)) ((dil_degree _ _).trans hd))

theorem Core.ok.H_eq (hx : x.ok e) (ha : 1 ≤ a) (hg : e.ok a) (hl : lam ≠ 0) :
    x.H e a lam = C (lam^(e.M a)) * reflect (e.s₀+1+K₀ a) (x.P a lam) := by
  rw [hg.sK ha];exact H_reflect hx.c_bound (hx.D_bound ha lam) hl

end CriticalFeedback.Reflection
