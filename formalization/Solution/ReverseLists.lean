module

public import Solution.ReverseRows

/-! # Simultaneous reversal, including a possible loss of degree in the limits -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {q : ℝ} {s : Lists} {H : Generators s.n} {x : Sample s}

@[expose] def rowDegree (s : Lists) (i : Fin s.n) :=
  if i.val < s.f then s.dF else if i.val < s.f+s.g then s.dG else 0

@[expose] def rowFactor (s : Lists) (q : ℝ) (i : Fin s.n) :=
  if i.val < s.f then (q^i.val)^s.dF
  else if i.val < s.f+s.g then (q^(i.val-s.f))^s.dG else 1

theorem rowDegree_sum (hs : s.valid) : ∑ i, rowDegree s i = 2*s.pow+s.h := by
  have hc := hs.cap_eq
  unfold cap at hc
  have he : ∑ i, rowDegree s i = s.f*s.dF + s.g*s.dG := by
    unfold rowDegree Lists.n
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_add]
    simp
  rw [he,Lists.pow]
  exact_mod_cast (show (s.f:ℤ)*s.dF+s.g*(s.dG:ℤ) = 2*(ν s.f s.g:ℤ)+s.h by omega)

theorem rowFactor_ne (s : Lists) (hq : validQ q) : ∏ i, rowFactor s q i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  unfold rowFactor
  split_ifs <;> first | exact pow_ne_zero _ (pow_ne_zero _ hq.ne) | exact one_ne_zero

theorem reverse_common (hs : s.valid) (hq : validQ q)
    (hh : paired s.dF s.dG H) (i : Fin s.n) :
    reflect (2*s.pow+s.h) (common s q H (unitV i)) =
      C (∏ r, rowFactor s q r) * common s q⁻¹ (reverseRows s H) (unitV i) := by
  let M := baseMat s.f s.g 0 q H (unitV i)
  let N := baseMat s.f s.g 0 q⁻¹ (reverseRows s H) (unitV i)
  have hM (u v) : (M u v).natDegree ≤ rowDegree s u := by
    unfold M baseMat rowDegree
    rw [of_apply]
    split
    · exact grade_nat.mp ((hh.1 v).dilHom _)
    split
    · exact grade_nat.mp ((hh.2.1 v).dilHom _)
    simp [unitV];split <;> simp
  have he : (Matrix.of fun u v => reflect (rowDegree s u) (M u v)) =
      Matrix.of fun u v => C (rowFactor s q u) * N u v := by
    ext u v : 1
    simp only [of_apply,M,N,baseMat,rowDegree,rowFactor]
    split
    · exact reflect_step_row hq hh.1 _ _
    split
    · exact reflect_step_row hq hh.2.1 _ _
    unfold unitV
    split <;> simp [reflect_one,reflect_zero]
  change reflect _ M.det = _ * N.det
  rw [← rowDegree_sum hs,reflect_graded_rows M _ hM,he,Matrix.det_mul_column,map_prod]

@[expose] def reverseSample (q : ℝ) (x : Sample s) : Sample s :=
  ⟨reverseRows s x.rows, x.σ * ∏ i, rowFactor s q i,
    x.α / (q^s.f)^s.dF,x.β / (q^s.g)^s.dG,reflect s.jGrade x.J,reflect s.wGrade x.W⟩

theorem sampleAt.reverseU (hx : sampleAt s q x) (hs : s.valid) (hq : validQ q) :
    covector s q⁻¹ (reverseSample q x) = reflect s.h ∘ covector s q x := by
  have hr : paired s.dF s.dG (reverseSample q x).rows := hx.1.reverse
  funext i
  have hi := common_apply (q := q⁻¹) (x := reverseSample q x) hr.1 hr.2.1 (unitV i)
  rw [applyV_unitV] at hi
  have he := congrArg (reflect (2*s.pow+s.h)) (hx.apply (unitV i))
  rw [applyV_unitV,reflect_prefix (hx.Ugrade hs i),reflect_C_mul,reverse_common hs hq hx.1] at he
  apply mul_left_cancel₀ (pow_ne_zero s.pow (X_ne_zero (R := ℝ)))
  rw [hi,Function.comp_apply,he,reverseSample,map_mul,mul_assoc]

theorem sampleAt.reverse (hx : sampleAt s q x) (hs : s.valid) (hq : validQ q) :
    sampleAt s q⁻¹ (reverseSample q x) := by
  refine ⟨hx.1.reverse,mul_ne_zero hx.2.1 (rowFactor_ne s hq),
    div_ne_zero hx.2.2.1 (pow_ne_zero _ (pow_ne_zero _ hq.ne)),
    div_ne_zero hx.2.2.2.1 (pow_ne_zero _ (pow_ne_zero _ hq.ne)),?_⟩
  dsimp only
  rw [hx.reverseU hs hq]
  exact ⟨reflect_target hq (hx.Ugrade hs) hx.1.1 (hx.Jgrade hs) (by have := hs.j;omega) hx.J,
    reflect_target hq (hx.Ugrade hs) hx.1.2.1 (hx.Wgrade hs) (by have := hs.w;omega) hx.W⟩

theorem reverseLists : ReverseLists := by
  intro s q hs hq
  refine ⟨fun x hx => ⟨reverseSample q x,hx.reverse hs hq,rfl,hx.reverseU hs hq,rfl,rfl⟩,?_⟩
  rintro J W ⟨x,hx,hj,hw⟩
  exact ⟨fun i => reverseSample q (x i),fun i => (hx i).reverse hs hq,hj.reflect,hw.reflect⟩

end CriticalFeedback.Dilation
