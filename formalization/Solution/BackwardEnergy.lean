module

public import Solution.ReflectionEnergy

/-! # Orthogonality at a fixed dilation and control of all first limits -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation

theorem Size.valid.L_four {d : Size} (hd : d.valid) : 4 ≤ d.L := by
  have hp : 3 ≤ d.p := by unfold Size.p;have := hd.2.1;omega
  have hm := Nat.mul_le_mul hd.2.2.2 hp
  unfold Size.L Size.n
  omega

namespace Centered
variable {d : Size} {q : ℝ} {x : ℕ → Sample (layout d)}

@[expose] def backCost (d : Size) := d.L-4+2*d.e

theorem cost_eq (hd : d.valid) :
    let s := layout d
    (s.w₀:ℤ) + 2*s.dF-4*s.f = backCost d := by
  have hg := hd.g_eq
  have hl := L_grade hd
  have hb := (valid hd).w₀.2
  have h4 := hd.L_four
  unfold backCost
  have := hd.dG_eq
  dsimp only [layout,Size.D] at hb hl ⊢
  omega

theorem cost_lt (hd : d.valid) : backCost d < top d ∧ backCost d < d.L-d.e ∧
    (d.L-d.e) + backCost d < top d + top d := by
  have := hd.L_four
  have := hd.2.2.1
  unfold backCost top
  omega

theorem center_coprime (hd : d.valid) :
    IsCoprime (P (top d)) (P (d.L-d.e)) := by
  have := hd.L_four
  have := hd.2.2.1
  rcases show d.e = 0 ∨ d.e = 1 by omega with he|he
  · rw [top,he,Nat.sub_zero,Nat.add_zero]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d.L)] using P_coprime (d.L-1)
  · rw [top,he,Nat.sub_add_cancel (by omega : 1 ≤ d.L)]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d.L)] using (P_coprime (d.L-1)).symm

@[expose] def monoSeq (d : Size) (q : ℝ) (x : ℕ → Sample (layout d)) (i : ℕ) :=
  monicBack (layout d) q (x i)

theorem normal.mono_grade (h : normal d q x) (hd : d.valid) (hq : validQ q) (i : ℕ) :
    grade (top d) (monoSeq d q x i) := by
  rw [← j_grade hd]
  exact monicBack_grade (valid hd) hq (h.1.1 _)

theorem normal.mono_top (h : normal d q x) (hd : d.valid) (hq : validQ q) (i : ℕ) :
    (monoSeq d q x i).coeff (top d) = 1 := by
  rw [← j_grade hd]
  exact monicBack_top (valid hd) hq (h.1.1 _) (by rw [j_grade hd];exact (h.2 i).2.2.1)

theorem normal.along (h : normal d q x) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    normal d q (fun i => x (φ i)) :=
  ⟨⟨fun i => h.1.1 (φ i),h.1.2.1.along hφ,h.1.2.2.along hφ⟩,fun i => h.2 (φ i)⟩

theorem normal.mono_relation (h : normal d q x) (hd : d.valid) (hq : validQ q) (i : ℕ) (c : ℝ) :
    ∃ D H : RPoly, grade (top d) D ∧ grade (backCost d) H ∧
      (C c * monoSeq d q x i) * dilHom q⁻¹ (C c * monoSeq d q x i) =
      (x i).J * D + (x i).W * H := by
  obtain ⟨D,H,hd',hh,he⟩ := back_identity (valid hd) hq (h.1.1 i)
  rw [j_grade hd] at hd'
  rw [cost_eq hd] at hh
  refine ⟨C (c^2)*D,C (c^2)*H,hd'.scale _,hh.scale _,?_⟩
  rw [mul_left_comm (x i).J,mul_left_comm (x i).W,← mul_add,← he,monoSeq,map_mul,
    dilHom_C,map_pow]
  ring

theorem orthogonal_energy (hd : d.valid) {B D H : RPoly}
    (hb : grade (top d) B) (hD : grade (top d) D) (hH : grade (backCost d) H)
    (he : B*dilHom q⁻¹ B = P (top d)*D + P (d.L-d.e)*H) :
    energy q B = sign (top d) * (q⁻¹)^(top d) * (B.coeff (top d))^2 := by
  obtain ⟨_,h₁,h₂⟩ := cost_lt hd
  have hH' := grade_nat.mp hH
  have hlo : (P (d.L-d.e)*H).natDegree < top d+top d := by
    apply natDegree_mul_le.trans_lt
    rw [P_degree];omega
  have ht := congrArg (fun p : RPoly => p.coeff (top d+top d)) he
  rw [coeff_mul_add_eq_of_natDegree_le (grade_nat.mp hb) (grade_nat.mp (hb.dilHom q⁻¹)),
    coeff_dilHom,coeff_add,coeff_eq_zero_of_natDegree_lt hlo,add_zero,
    coeff_mul_add_eq_of_natDegree_le (P_degree _).le (grade_nat.mp hD),P_top,one_mul] at ht
  rw [energy,he,sc_add,sc_top (grade_nat.mp hD),sc_top (hH'.trans h₁.le),
    coeff_eq_zero_of_natDegree_lt (hH'.trans_lt h₁),← ht]
  ring

theorem normal.limit_energy (h : normal d q x) (hd : d.valid) (hq : validQ q)
    {c : ℕ → ℝ} {B : RPoly} (hb : PolyLimit (top d) (fun i => C (c i) * monoSeq d q x i) B) :
    energy q B = sign (top d) * (q⁻¹)^(top d) * (B.coeff (top d))^2 := by
  have ha : backCost d < (P (top d)).natDegree := by rw [P_degree];exact (cost_lt hd).1
  obtain ⟨D,H,hD,hH,he⟩ := relation_limit h.1.2.1 h.1.2.2 (P_shape _).1.ne_zero
    (P_shape _).1.ne_zero (center_coprime hd) (Or.inr ha)
    (hb.coeffs.mul (dilate_limit (tendsto_const_nhds (x := q⁻¹)) hb.coeffs))
    (fun i => h.mono_relation hd hq i (c i))
  exact orthogonal_energy hd (grade_nat.mpr hb.1) hD hH he

end Centered
end CriticalFeedback.Dilation
