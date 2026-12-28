module

public import Solution.DeformedRows

/-! # The normal has simple poles, even when both rows are singular -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection

theorem res_minor {x a b c d r t u v : ℝ} {F G H K : RF}
    (hf : Val x (F + scalar a / (tRF-scalar x)) r)
    (hg : Val x (G + scalar b / (tRF-scalar x)) t)
    (hh : Val x (H + scalar c / (tRF-scalar x)) u)
    (hk : Val x (K + scalar d / (tRF-scalar x)) v)
    (he : a*d = b*c) : Res x (F*K-G*H) (r*(-d)-t*(-c)-(a*v-b*u)) := by
  have hc (y z : ℝ) (S : RF) (hs : Val x (S + scalar y / (tRF-scalar x)) z) :
      Res x S (-y) := by
    have ht := (Res.of_val hs).sub (Res.simple x y)
    rwa [add_sub_cancel_right,zero_sub] at ht
  have hv := (((hc _ _ _ hk).left hf).sub ((hc _ _ _ hh).left hg)).sub
    (((Res.simple x a).mul hk).sub ((Res.simple x b).mul hh))
  have he' : scalar a / (tRF-scalar x) * (scalar d / (tRF-scalar x)) =
      scalar b / (tRF-scalar x) * (scalar c / (tRF-scalar x)) := by
    unfold scalar
    rw [div_mul_div_comm,div_mul_div_comm,← map_mul,← map_mul,he]
  convert hv using 1
  linear_combination he'

variable {J a : ℕ} {D : Nodes J} {lam s : ℝ}

theorem cross_component (j : Fin 3) : ∃ k l : Fin 3, ∀ {R : Type} [CommRing R]
    (U V : Fin 3 → R), cross U V j = U k * V l - U l * V k := by
  fin_cases j
  · exact ⟨1,2,fun _ _ => rfl⟩
  · exact ⟨2,0,fun _ _ => rfl⟩
  · exact ⟨0,1,fun _ _ => rfl⟩

theorem normal_val {x : ℝ} (hx : ∀ i, x ≠ D.z i) (lam s : ℝ) (Y : Three a) (j : Fin 3) :
    Val x (normal (rowsOn a D lam s Y) j) (rowValue (normal (rowsOn a D lam s Y)) x j) := by
  obtain ⟨k,l,h⟩ := cross_component j
  apply val_actual
  rw [normal,h]
  exact ((rows_regular hx _ _ _ _ k).mul (rows_regular hx _ _ _ _ l)).sub
    ((rows_regular hx _ _ _ _ l).mul (rows_regular hx _ _ _ _ k))

theorem normal_res (hd : Valid a D) (lam s : ℝ) (Y : Three a) (i : Fin J) (j : Fin 3) :
    Res (D.z i) (normal (rowsOn a D lam s Y) j)
      (-s * D.ξ i * cross (Lrows a D lam s Y i) (Trows a D lam s Y i) j) := by
  obtain ⟨k,l,h⟩ := cross_component j
  rw [normal,h,h]
  have ht := res_minor (rows_regular_part hd lam s Y 0 k i) (rows_regular_part hd lam s Y 0 l i)
    (rows_regular_part hd lam s Y 1 k i) (rows_regular_part hd lam s Y 1 l i)
    (by simp only [poleCoeff];ring)
  convert ht using 1
  simp [poleCoeff,Trows,omega,perp,Fin.sum_univ_succ]
  ring

theorem normal_perp (R : Mat RF 2 3) (k : Fin 2) : dot (normal R) (R k) = 0 := by
  fin_cases k
  · exact cross_dot_l _ _
  · exact cross_dot_r _ _

theorem normal_response (R : Mat RF 2 3) (lam : ℝ) (hl : lam ≠ 0) (j : Fin 3) :
    cross (normal R) (stretch lam ∘ normal R) j / tRF =
      response lam R 1 * stretch lam (R 0 j) - response lam R 0 * stretch lam (R 1 j) := by
  have he : stretch lam ∘ normal R = cross (stretch lam ∘ R 0) (stretch lam ∘ R 1) := by
    rw [stretch_eq hl,normal,map_cross]
  rw [he,cross_triple,dot_symm,dot_symm (normal R),response,response,Function.comp_apply,
    Function.comp_apply]
  ring

end CriticalFeedback.Reflection
