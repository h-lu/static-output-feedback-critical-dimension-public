module

public import Solution.ReflectedPlane

/-! # Fixed-degree recovery of a polynomial from a rational limit

A window starting at the leading degree of the limiting denominator is
triangular at the limit, even if the earlier denominators have higher
degrees. Its inverse recovers every coefficient.
-/

public section
noncomputable section
open Matrix Polynomial Filter Topology Finset
namespace CriticalFeedback

variable {ι : Type} {l : Filter ι} {k m : ℕ} {u v : ι → RPoly} {a b : RPoly}

@[expose] def convolutionBlock (k m : ℕ) (p : RPoly) : Mat ℝ (k+1) (k+1) :=
  Matrix.of fun i j => (X^j.val * p).coeff (m+i.val)

theorem convolution_det (k : ℕ) (hb : b ≠ 0) :
    (convolutionBlock k b.natDegree b).det ≠ 0 := by
  rw [det_of_isUpperTriangular]
  · apply prod_ne_zero_iff.mpr
    intro i _
    rw [convolutionBlock,of_apply,coeff_X_pow_mul,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hb
  intro i j hij
  change j < i at hij
  rw [convolutionBlock,of_apply]
  apply coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_X_pow]
  omega

theorem convolution_apply (m : ℕ) (p : RPoly) (ha : a.natDegree ≤ k) :
    convolutionBlock k m p *ᵥ (fun i => a.coeff i.val) =
      (fun i => (a*p).coeff (m+i.val)) := by
  funext i
  conv_rhs => rw [a.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le ha)]
  rw [sum_mul,finsetSum_coeff,← Fin.sum_univ_eq_sum_range,mulVec,dotProduct]
  exact sum_congr rfl fun j _ => by rw [mul_assoc,coeff_C_mul,convolutionBlock,of_apply,mul_comm]

theorem CoeffTendsto.block (h : CoeffTendsto l v b) (k m : ℕ) :
    Tendsto (fun i => convolutionBlock k m (v i)) l (𝓝 (convolutionBlock k m b)) :=
  tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun j =>
    ((CoeffTendsto.const l (X^j.val)).mul h) _

theorem recover_coeff {w : ι → RPoly} (hk : ∀ᶠ i in l, (w i).natDegree ≤ k)
    (hu : CoeffTendsto l u a) (hv : CoeffTendsto l v b) (hb : b ≠ 0)
    (he : ∀ᶠ i in l, w i * v i = u i) :
    ∃ g : ℕ → ℝ, ∀ j, Tendsto (fun i => (w i).coeff j) l (𝓝 (g j)) := by
  let m := b.natDegree
  let M := convolutionBlock k m
  have hn : (M b).det ≠ 0 := convolution_det k hb
  have ht := hv.block k m
  have hi := (continuousAt_matrix_inv (M b)
    (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hn)).tendsto.comp ht
  have hd : ∀ᶠ i in l, (M (v i)).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp ht).eventually_ne hn
  let z : Fin (k+1) → ℝ := (M b)⁻¹ *ᵥ fun j => a.coeff (m+j.val)
  refine ⟨fun j => if h : j < k+1 then z ⟨j,h⟩ else 0,fun j => ?_⟩
  dsimp only
  split_ifs with hj
  · let J : Fin (k+1) := ⟨j,hj⟩
    have ht' : Tendsto (fun i => ((M (v i))⁻¹ *ᵥ fun r => (u i).coeff (m+r.val)) J)
        l (𝓝 (z J)) := by
      simp only [z,mulVec,dotProduct]
      refine tendsto_finsetSum (f := fun r i => (M (v i))⁻¹ J r * (u i).coeff (m+r.val)) univ ?_
      exact fun r _ => ((continuous_apply_apply J r).continuousAt.tendsto.comp hi).mul (hu _)
    apply ht'.congr'
    filter_upwards [hd,he,hk] with i hi' he' hk'
    rw [← he',← convolution_apply _ _ hk',mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi'),
      one_mulVec]
  refine tendsto_const_nhds.congr' ?_
  exact hk.mono fun i hi' => (coeff_eq_zero_of_natDegree_lt (show (w i).natDegree < j by omega)).symm

theorem FracLim.recover [l.NeBot] {x : RF} {w : ι → RPoly}
    (h : FracLim l (fun i => embed (w i)) x) (hk : ∀ᶠ i in l, (w i).natDegree ≤ k) :
    ∃ p, Converges l k w p ∧ embed p = x := by
  obtain ⟨u,v,a,b,hu,hv,hb,he,hx⟩ := h
  have hr : ∀ᶠ i in l, w i * v i = u i := by
    filter_upwards [he,hv.eventually_ne hb] with i hi hn
    exact embed_injective (by rw [map_mul,hi,div_mul_cancel₀ _ (embed_ne_zero.mpr hn)])
  obtain ⟨g,hg⟩ := recover_coeff hk hu hv hb hr
  obtain ⟨p,hp⟩ := exists_converges_of_coeffs hk hg
  exact ⟨p,hp,(FracLim.polynomial hp.coeffs).unique ⟨_,_,_,_,hu,hv,hb,he,hx⟩⟩

end CriticalFeedback
