module

public import Solution.MovingCore
public import Solution.SharpExtraction

/-! # The exact order estimate on a tracked reciprocal root -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {c D : RPoly} {z : ℕ → ℂ} {α : ℂ}

theorem recovered.beta_bound (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a)
    (hm : Positive a M) (hr : Rule a M y χ) :
    IsBigO atTop (fun i => (normalize a e (-1) (v i)).β) (fun _ => (1:ℝ)) := by
  obtain ⟨δ,B,hδ,_,_,hb⟩ := bounds a e M y χ ha hg hm hr
  apply IsBigO.of_bound B
  filter_upwards [h.2.1,h.to_zero.eventually (eventually_lt_nhds hδ)] with i hi ht
  obtain ⟨hp,hv,hn⟩ := hi
  simp only [norm_one,mul_one,Real.norm_eq_abs,normalize,abs_div,abs_of_pos (pow_pos hn 2)]
  rw [div_le_iff₀ (pow_pos hn _)]
  exact (hb (ρ i) (-1) hp ht (by simpa using hδ) _ hv).2.2.2.2.2

theorem SharpLimit.beta_order (s : SharpLimit a e M y χ ρ v c D)
    (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M)
    (hr : Rule a M y χ) : IsBigO atTop
      (fun i => ((ρ i)^(e.g+1)*(v i).ratio a e (ρ i))^2*(normalize a e (-1) (v i)).β)
      (fun i => (ρ i)^(2*e.g+2)) := by
  obtain ⟨u,_,hu⟩ := s.2.2.2.2.2.1
  have he := ((isBigO_refl (fun i => (ρ i)^(e.g+1)) atTop).mul (hu.isBigO_one ℝ)).pow 2
  exact (he.mul (h.beta_bound ha hg hm hr)).congr (fun _ => rfl)
    (fun i => by rw [mul_one,mul_one,← pow_mul,show (e.g+1)*2=2*e.g+2 by omega])

theorem atC_product (p : RPoly) (x : ℂ) :
    atC (evenProduct p) x = atC p x * atC p (-x) := by rw [evenProduct,atC_mul,atC_neg]

theorem atC_product_neg (p : RPoly) (x : ℂ) :
    atC (evenProduct p) (-x) = atC (evenProduct p) x := by
  rw [atC_product,atC_product,neg_neg,mul_comm]

theorem Chart.pi_product {V : Chart} {x : ℂ} {t : ℝ}
    (hp : 0 < t) (hv : V.ok a e y χ t (-1)) (hn : 0 < V.normN a e (-1))
    (hz : atC (V.core.barD e a (-1)) (t*x) = 0) :
    atC (evenProduct (piScale a e y χ t V)) x *
      ((phase a e:ℂ) * atC (V.core.barW e) (t*x)) =
    Complex.ofReal ((t^(e.g+1)*V.ratio a e t)^2*(normalize a e (-1) V).β) *
      atC (V.core.barY e a (-1)) (t*x) := by
  have he := Chart.at_infinity hv hz
  dsimp only at he
  rw [← shift_beta hp hn,atC_product]
  simp only [piScale,atC_mul,atC_C,atC_dilate,mul_neg,Complex.ofReal_mul,Complex.ofReal_pow]
  linear_combination (Complex.ofReal (t / V.core.T e a (-1) t))^2*he

theorem Track.product_bound (hz : Track a e ρ v z α)
    (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M)
    (hr : Rule a M y χ) (hl : l.ok a e) (hrig : l.rigid a e)
    (s : SharpLimit a e M y χ ρ v c D) :
    IsBigO atTop (fun i => atC (evenProduct (piScale a e y χ (ρ i) (v i))) (z i))
      (fun i => (ρ i)^(order a e)) := by
  have hw := (atC_limit h.barW (scale_to_zero h.1 hz.1)).const_mul (phase a e:ℂ)
  rw [atC_zero] at hw
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr (phase_ne a e))
    (Complex.ofReal_ne_zero.mpr (hl.W_coeff hrig))
  have hb := (ofReal_bound (s.beta_order h ha hg hm hr)).mul (hz.Y_bound ha h.1 h.2.2.2.2.1)
  have ht := hb.mul ((hw.inv₀ hn).isBigO_one ℝ)
  refine ht.congr' ?_ (Eventually.of_forall fun i => by
    dsimp only
    rw [mul_one,← pow_add,show 2*e.g+2+(2*r a+1) = order a e by unfold order;omega])
  filter_upwards [h.2.1,hz.2,hw.eventually_ne hn] with i hi he ht'
  rw [← Chart.pi_product hi.1 hi.2.1 hi.2.2 he,mul_inv_cancel_right₀ ht']

theorem evenProduct_limit {m : ℕ} {q : ℕ → RPoly} {Q : RPoly} (ht : PolyLimit m q Q) :
    PolyLimit (m+m) (fun i => evenProduct (q i)) (evenProduct Q) := by
  have he := ht.prod (dilated_limit ht (l := fun _ => -1) tendsto_const_nhds)
  simpa only [evenProduct,dil_minus] using he

theorem rootSeparation : RootSeparation := by
  intro a e M y χ ρ v l c D α z w ha hg hm hr h hl hrig s hz hw P Pρ hd
  have hz' := hz.product_bound h ha hg hm hr hl hrig s
  have hw' := hw.product_bound h ha hg hm hr hl hrig s
  have hw₀ : Tendsto (fun i => -w i) atTop (𝓝 α) := by simpa using hw.1.neg
  have hp : PolyLimit _ Pρ P := evenProduct_limit s.2.2.2.2.2.2.1
  refine ⟨?_,diffQuot_limit hp hz.1 hw₀,?_⟩
  · intro t ht
    rcases ht with rfl|ht
    · exact ⟨hz.Y_bound ha h.1 h.2.2.2.2.1,hz'⟩
    have he : t = w := ht
    subst t
    exact ⟨hw.Y_bound ha h.1 h.2.2.2.2.1,hw'⟩
  have hb : IsBigO atTop (fun i => atC (Pρ i) (-w i)) (fun i => (ρ i)^(order a e)) :=
    hw'.congr (fun i => (atC_product_neg _ _).symm) (fun _ => rfl)
  simpa only [sub_neg_eq_add] using diffQuot_bound hp hz.1 hw₀ hd (hz'.sub hb)

end CriticalFeedback.Reflection
