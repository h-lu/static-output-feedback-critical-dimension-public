module

public import Solution.ReversedNorms

/-! # Adding the final line by subtracting its residual value -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Centered
variable {n h D : ℕ} {s : Lists} {x : Sample s} {d : Size}

theorem BiLim.phi {u g : ℕ → Vec n} {U G : Vec n}
    (hu : vlim h u U) (hg : vlim D g G) (hh : ∀ i, gradeV D (g i)) :
    BiLim D (fun i => phi2 (u i) (g i)) (phi2 U G) := by
  refine ⟨phi_degree _ hg.grade,fun i => phi_degree _ (hh i),fun j => ?_⟩
  simp only [phi_coeff]
  exact (hu.apply (hg.coeff _)).coeffs

@[expose] def corrected (s : Lists) (q a : ℝ) (U G : Vec s.n) (W : RPoly) :=
  phi2 U G - factors s.g q * C (C a*W)

theorem corrected_dvd {q : ℝ} (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) :
    factors (s.g+1) q ∣ corrected s q (μ s q x) (covector s q x) x.rows.G x.W := by
  obtain ⟨A,ha,_,_,he⟩ := factor_exists hs hq hx (show s.dG = s.g+(s.dG-s.g) by
    have := hs.2.2.2;omega)
  rw [corrected,ha,← mul_sub,factors_succ]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr (by rw [IsRoot,eval_sub,eval_C,he,sub_self]))

theorem corrected_limit {q a : ℕ → ℝ} {r b : ℝ} {u g : ℕ → Vec s.n} {U G : Vec s.n}
    {w : ℕ → RPoly} {W : RPoly}
    (hq : Tendsto q atTop (𝓝 r)) (ha : Tendsto a atTop (𝓝 b))
    (hu : vlim s.h u U) (hg : vlim s.dG g G) (hh : ∀ i, gradeV s.dG (g i))
    (hw : CoeffTendsto atTop w W)
    (hd : ∀ i, factors (s.g+1) (q i) ∣ corrected s (q i) (a i) (u i) (g i) (w i)) :
    factors (s.g+1) r ∣ corrected s r b U G W :=
  ((BiLim.phi hu hg hh).sub ((BiLim.factors_lim hq s.g).mul
    (BiLim.scalar (hw.C_mul ha)))).closed hq hd

variable {q a : ℝ} {U G : Vec (layout d).n}

theorem First.reverse (h : First d q U G a) (hd : d.valid) (hc : d.centered) (hq : validQ q) :
    let s := layout d
    ∃ x, tendsTo s q⁻¹ (sqSub (V₀ d)) (X^d.e*sqSub (E₀ d)) x ∧
      vlim s.h (fun i => covector s q⁻¹ (x i)) (reflect s.h ∘ U) ∧
      vlim s.dG (fun i => (x i).rows.G) (reflect s.dG ∘ G) ∧
      Tendsto (fun i => μ s q⁻¹ (x i)) atTop (𝓝 (a*reverseFactor s q)) := by
  obtain ⟨x,hx,hu,hg,ha⟩ := h
  obtain ⟨hj,hw,_⟩ := centerNodes d hd hc
  conv_rhs at hj => lhs;rw [← j_grade hd]
  conv_rhs at hw => lhs;rw [← w_grade hd]
  refine ⟨fun i => reverseSample q (x i),⟨fun i => (hx.1.1 i).reverse (valid hd) hq,
    by rw [hj];exact hx.1.2.1.reflect,by rw [hw];exact hx.1.2.2.reflect⟩,?_,hg.reflect,?_⟩
  · simp_rw [(hx.1.1 _).reverseU (valid hd) hq]
    exact hu.reflect
  exact (ha.mul_const _).congr' (Eventually.of_forall fun _ => (reverse_mu hq _).symm)

theorem First.corrected (h : First d q U G a) (hd : d.valid) (hc : d.centered) (hq : validQ q) :
    let s := layout d
    factors (s.g+1) q⁻¹ ∣ corrected s q⁻¹ (a*reverseFactor s q)
      (reflect s.h ∘ U) (reflect s.dG ∘ G) (X^d.e*sqSub (E₀ d)) := by
  obtain ⟨x,hx,hu,hg,ha⟩ := h.reverse hd hc hq
  exact corrected_limit tendsto_const_nhds ha hu hg (fun i => (hx.1 i).1.2.1)
    hx.2.2.coeffs (fun i => corrected_dvd (valid hd) hq.inv (hx.1 i))

theorem pairs_at_reflection (r : ℕ) :
    factors (2*r) (-1) = (X^2-C (X^2) : Polynomial RPoly)^r := by
  induction r with
  | zero => simp [factors]
  | succ r h =>
    rw [Nat.mul_succ,factors_succ,factors_succ,h,pow_succ _ (2*r),Even.neg_one_pow (even_two_mul r),
      pow_succ]
    simp only [one_mul,map_one,map_neg,neg_mul,map_pow]
    ring

end CriticalFeedback.Dilation.Centered
