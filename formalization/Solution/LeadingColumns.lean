module

public import Solution.TopAction

/-! # Vanishing of the leading covector on the two endpoint columns -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n : ℕ} {s : Lists} {q : ℝ} {d : Size} {γ : ℝ} {z : SecondData (layout d)}

theorem top_derivative (U G : Vec n) (r : ℕ) (π j k : ℕ) (c : ℝ) (hp : π ≤ 1) :
    (applyV (constV (vCoeff U r)) (deriv (scaleV (C c) (part π G)) j)).coeff k =
      ((k+j).descFactorial j : ℝ) * c *
        (applyV (constV (vCoeff U r)) G).coeff (2*(k+j)+π) := by
  simp only [applyV,finsetSum_coeff,deriv_scale,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [constV,Function.comp_apply,coeff_C_mul,scaleV,deriv,part,coeff_iterate_derivative,
    nsmul_eq_mul,coeff_parity hp]
  ring

theorem first_high {X : ℕ → Sample s} {A U : Vec s.n} {W : RPoly} {π j : ℕ} {c : ℝ}
    (hs : s.valid) (hq : validQ q) (hx : ∀ i, sampleAt s q (X i)) (hb : ∀ i, (X i).β = 1)
    (hw : PolyLimit s.wGrade (fun i => (X i).W) W) (hl : W.natDegree < s.wGrade)
    (hu : vlim s.h (fun i => covector s q (X i)) U)
    (hy : vlim s.dG (fun i => scaleV (C c) (part π (X i).rows.G)) A)
    (hp : π ≤ 1) (hj : jBase s ≤ 2*j+π) :
    applyV (constV (vCoeff U s.h)) (deriv A j) = 0 := by
  ext k
  rw [coeff_zero]
  have ht := (top_G_limit hs hq hx hb hw hl (k := 2*(k+j)+π) (by omega)).const_mul
    (((k+j).descFactorial j:ℝ)*c)
  rw [mul_zero] at ht
  exact tendsto_nhds_unique (((hu.coeff s.h).apply (hy.deriv j)).coeffs k)
    (ht.congr' (Eventually.of_forall fun i => (top_derivative _ _ _ _ _ _ _ hp).symm))

theorem first.top_columns {a : FirstData (layout d)} (h : first d γ q false a)
    (hd : d.valid) (ho : equalOdd d) :
    let T := constV (vCoeff a.v.U (layout d).h)
    applyV T a.v.Cstar = 0 ∧ applyV T a.v.Dstar = 0 := by
  obtain ⟨hq,x,⟨hx,_,hw⟩,hp,hv,_⟩ := h
  have hs := Move.valid hd (.inl ho.1)
  have hb (i) : (x i).β = 1 := (show (x i).α = 1 ∧ (x i).β = 1 from (hp i).2).2
  have hl : (W d (center γ q)).natDegree < (layout d).wGrade := by
    rw [W,ite_eq_left ho.1.1,(P_translate _ _).1,(Move.grades hd (.inl ho.1)).2]
    have := hd.L_four
    omega
  have hu : vlim (layout d).h (fun i => covector (layout d) q (x i)) a.v.U := hv.1
  have hc : vlim (layout d).dG (fun i => (rowTable (layout d) q (x i)).C) a.v.rows.C := hv.2.1.2.2.1
  have he : vlim (layout d).dG (fun i => (rowTable (layout d) q (x i)).D) a.v.rows.D := hv.2.1.2.2.2
  simp only [C_scale] at hc
  simp only [D_scale] at he
  obtain ⟨_,_,_,_,_,_,hg,_,hj⟩ := ho.dims hd
  exact ⟨first_high hs hq hx hb hw hl hu hc (by omega) (by unfold nC;omega),
    first_high hs hq hx hb hw hl hu he (by omega) (by unfold nD;omega)⟩

theorem rho_eq (hd : d.valid) (ho : equalOdd d) :
    rho d z = constV (vCoeff z.v.U (layout d).h) := by
  have hh := (ho.dims hd).2.2.2.1
  funext i
  simp only [rho,constV,vCoeff,Values.R,part,Function.comp_apply,
    coeff_parity (show 0 ≤ 1 by decide),Nat.add_zero,hh]

theorem second.rho_columns (h : second d γ false z) (hd : d.valid) (ho : equalOdd d) :
    applyV (rho d z) z.v.Cstar = 0 ∧ applyV (rho d z) z.v.Dstar = 0 := by
  obtain ⟨q,a,h⟩ := h
  rw [rho_eq hd ho]
  have ht := h.2.2.1
  have hu := ht.1.coeff (layout d).h
  have hc := ht.2.1.2.2.1.deriv (nC (layout d))
  have he := ht.2.1.2.2.2.deriv (nD (layout d))
  exact ⟨(hu.apply hc).coeffs.unique (CoeffTendsto.const _ 0)
    (Eventually.of_forall fun i => ((h.2.1 i).top_columns hd ho).1),
    (hu.apply he).coeffs.unique (CoeffTendsto.const _ 0)
    (Eventually.of_forall fun i => ((h.2.1 i).top_columns hd ho).2)⟩

end CriticalFeedback.Dilation.Move

