module

public import Solution.ChebRecurrence

/-! # The second coordinate of the graph equation over the double cover -/

public section
noncomputable section
open Matrix Finset Polynomial
namespace CriticalFeedback.Dilation
open Bridge

variable {d : Size} {l : Block} {q c : ℝ} {G : Graph}

@[expose] def gapPoly (k : ℕ) := if k = 0 then 0 else P (k-1)

theorem gap_power (k : ℕ) (f : RPoly) :
    alternating (t^k * pullHom f) 1 =
      (t-swapHom t) * pullHom (gapPoly k * f) := by
  rw [alternating,map_one,mul_one,map_mul,swap_pull,mul_one,← sub_mul,map_pow]
  cases k with
  | zero => simp [gapPoly]
  | succ k =>
    rw [power_gap,map_mul,mul_assoc]
    simp [gapPoly]

theorem full_terms (hq : q ≠ 0) (hg : graphData d l q c G) :
    ∃ D : ℕ → ℕ → RPoly, D 0 0 = G.w ∧
      (∀ j u : ℕ, grade (gradeBound d ((l.i:ℤ)+j-d.a) u) (D j u)) ∧
      (∑ j ∈ range (l.r+1), ∑ u ∈ range (l.r+1-j),
        t^(l.r-j-u) * pullHom (D j u)) = t^(exponentN d l) * pullHom (C G.ξ) := by
  have ht (j u : ℕ) := (full_window hq l c G).weighted hq hg.2.2.2.1 j u
  simp only [Nat.cast_zero,mul_zero,zero_mul,zero_add,twist_zero hq,RGrade] at ht
  choose D hk he using ht
  refine ⟨D,?_,hk,?_⟩
  · apply embed_injective
    rw [he,Marks.grouped_zero]
    simp
  rw [pullHom_C,mul_comm (t^exponentN d l),← hg.2.2.2.2,bigH,lifted_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← cover_embed,he,map_mul,map_mul,cover_embed]
  change _ = pullHom G.w * _
  rw [map_mul]
  ring

theorem graph_gap (hq : q ≠ 0) (hg : graphData d l q c G) :
    ∃ D : ℕ → ℕ → RPoly, D 0 0 = G.w ∧
      (∀ j u : ℕ, grade (gradeBound d ((l.i:ℤ)+j-d.a) u) (D j u)) ∧
      (∑ j ∈ range (l.r+1), ∑ u ∈ range (l.r+1-j),
        gapPoly (l.r-j-u) * D j u) = C G.ξ * gapPoly (exponentN d l) := by
  obtain ⟨D,hD,hk,he⟩ := full_terms hq hg
  refine ⟨D,hD,hk,?_⟩
  apply pull_injective
  apply mul_left_cancel₀ diff_ne
  have ht := congrArg (fun w => alternating w 1) he
  rw [mul_comm (C _)]
  simpa only [alternating_sum,gap_power,map_sum,Finset.mul_sum] using ht

theorem minorGrade.pivot_grade (h : minorGrade d l q c G) :
    grade (gradeBound d ((l.i:ℤ)-d.a) 0) G.w := by
  let r : Fin 0 → Fin l.r := Fin.elim0
  obtain ⟨p,hp,he⟩ := h.unsorted r r
  simp only [det_isEmpty,mul_one] at he
  have he' := embed_injective he
  simpa [he'] using hp

theorem minorGrade.pivot_bound (h : minorGrade d l q c G) (hd : d.valid) :
    G.w.natDegree ≤ d.L :=
  grade_nat.mp (h.pivot_grade.mono (grade_le_L hd le_rfl))

end CriticalFeedback.Dilation
