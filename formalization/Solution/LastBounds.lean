module

public import Solution.DeletedCovector
public import Support.Last

/-! # Uniform bounds for the six rows in their last scales -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n k : ℕ}

theorem normV_X_pow (k : ℕ) (Y : Vec n) : normV (scaleV (X^k) Y) = normV Y := by
  have he (p : RPoly) : coeffNorm (X^k*p) = coeffNorm p := by
    induction k with
    | zero => rw [pow_zero,one_mul]
    | succ k ih => rw [pow_succ',mul_assoc,coeffNorm_X_mul,ih]
  simp only [normV,scaleV,he]

theorem insert_bounded (n a b j : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, 0 < B ∧ ∀ (T : Form n) (Y : Vec n), gradeM a T → gradeV b Y →
      normM T ≤ R → normV Y ≤ R → normV (insertV T (deriv Y j)) ≤ B := by
  let D := {x : Form n × Vec n // gradeM a x.1 ∧ gradeV b x.2 ∧ normM x.1 ≤ R ∧ normV x.2 ≤ R}
  obtain ⟨B,hB,h⟩ := compact_bound (fun x : D => normV (insertV x.val.1 (deriv x.val.2 j))) (by
    intro x
    obtain ⟨φ,T,hφ,ht⟩ := compact_form (fun i => (x i).property.1) (fun i => (x i).property.2.2.1)
    obtain ⟨ψ,Y,hψ,hy⟩ := normV_compact hR (fun i => (x (φ i)).property.2.1)
      (fun i => (x _).property.2.2.2)
    exact ⟨_,_,hφ.comp hψ,((ht.along hψ).insert (hy.deriv j)).norm⟩)
  exact ⟨B,hB,fun T Y ht hy hm hn => h ⟨(T,Y),ht,hy,hm,hn⟩⟩

namespace Move
variable {d : Size} {γ : ℝ} {z : SecondData (layout d)}

@[expose] def lastRows (d : Size) (γ : ℝ) (z : SecondData (layout d)) : Fin 6 → Vec (layout d).n :=
  ![z.v.R, scaleV (C γ) z.v.S, scaleV (C γ⁻¹) z.v.rows.B,
    scaleV (C (if d.e = 1 then γ else 1)) z.v.rows.C,
    scaleV (C (if d.e = 1 then 1 else γ)) z.v.rows.D, scaleV (C γ⁻¹) (Z₀ d z)]

@[expose] def lastGrades (d : Size) : Fin 6 → ℕ :=
  let s := layout d
  ![s.H,s.H',s.dF,s.dG,s.dG,ell d-1]

theorem second.row_grades (h : second d γ false z) :
    graded (layout d) z.v := by
  obtain ⟨_,_,ha⟩ := h
  exact ha.2.2.1.graded

theorem second.last_grades (h : second d γ false z) (hd : d.valid) (hm : d.moving)
    (j : Fin 6) : gradeV (lastGrades d j) (lastRows d γ z j) := by
  obtain ⟨_,hr,hs,_⟩ := endpoints d hd hm _ _ _ h
  obtain ⟨_,_,hb,hc,he⟩ := h.row_grades
  have hz := (deletedCovector d hd hm _ _ h).2.1
  fin_cases j
  · exact hr
  · exact hs.scale γ
  · exact hb.scale γ⁻¹
  · exact hc.scale (if d.e = 1 then γ else 1)
  · exact he.scale (if d.e = 1 then 1 else γ)
  exact (hz.scale γ⁻¹).mono (by change zGrade d ≤ ↑(ell d-1:ℕ); unfold zGrade; split <;> omega)

theorem second.lastZ_norm (h : second d γ false z) (hd : d.valid) (hm : d.moving) :
    normV (scaleV (C γ⁻¹) (Z₀ d z)) =
      normV (insertV z.W₁ (deriv (scaleV (C γ⁻¹) z.v.rows.B) (nB (layout d)))) := by
  rw [← normV_X_pow (lam d) (scaleV _ _),scaleV_comm,(deletedCovector d hd hm _ _ h).1,
    deriv_scale,insert_scale]
  rfl

theorem last_bounds (hd : d.valid) (hm : d.moving) :
    ∃ M B : ℝ, 0 < M ∧ 0 < B ∧ ∀ γ z, second d γ false z → M ≤ |γ| →
      ∀ j, normV (lastRows d γ z j) ≤ B := by
  obtain ⟨a,b,M,_,hb,hM,hs⟩ := sharpScale d hd hm
  obtain ⟨P,hP,hp⟩ := parity_bound hd hm
  obtain ⟨D,hD,ht⟩ := CD_bound hd hm
  obtain ⟨C₀,hC,hc⟩ := small_row_bound hd hm
  obtain ⟨N,hN,hn⟩ := insert_bounded (layout d).n (ell d) (layout d).dF (nB (layout d)) hb
  let B := P+b+D+C₀*b+N
  refine ⟨M,B,hM,by dsimp only [B]; positivity,?_⟩
  intro γ z hz hg
  obtain ⟨hS,hB,_,hW⟩ := hs _ _ hg hz
  have h₀ : normV (scaleV (C γ⁻¹) z.v.rows.B) ≤ b := by
    rw [normV_scale,abs_inv,inv_mul_le_iff₀ (hM.trans_le hg),mul_comm]
    exact hB.2
  have h₁ (Y : Vec (layout d).n) (hy : normV Y ≤ C₀*normV z.v.S) :
      normV (scaleV (C γ) Y) ≤ C₀*b := by
    rw [normV_scale]
    apply (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hS.2 hC.le
  have h₂ : C₀*b ≤ B := by dsimp only [B];linarith
  have h₃ : D ≤ B := by dsimp only [B];linarith [mul_pos hC hb]
  have h₄ : b ≤ B := by dsimp only [B];linarith [mul_pos hC hb]
  intro j
  fin_cases j
  · exact (hp _ _ hz).1.trans (by dsimp only [B];linarith [mul_pos hC hb])
  · exact (normV_scale γ z.v.S).le.trans (hS.2.trans h₄)
  · exact h₀.trans h₄
  · change normV (scaleV (C (if d.e = 1 then γ else 1)) z.v.rows.C) ≤ B
    split
    next ho => exact (h₁ _ ((hc _ _ hz).1 ho)).trans h₂
    rw [map_one,scaleV_one]
    exact (ht _ _ hz).1.trans h₃
  · change normV (scaleV (C (if d.e = 1 then 1 else γ)) z.v.rows.D) ≤ B
    split
    · rw [map_one,scaleV_one]; exact (ht _ _ hz).2.trans h₃
    next ho =>
      have he : d.e = 0 := by have := hd.2.2.1;omega
      exact (h₁ _ ((hc _ _ hz).2 he)).trans h₂
  change normV (scaleV (C γ⁻¹) (Z₀ d z)) ≤ B
  rw [hz.lastZ_norm hd hm]
  apply le_trans _ (show N ≤ B by dsimp only [B];linarith [mul_pos hC hb])
  exact hn _ _ (fun i j => ((hz.JW_low hd hm).2 i j).mono (by omega))
    (hz.row_grades.2.2.1.scale _) hW h₀

end Move
end CriticalFeedback.Dilation
