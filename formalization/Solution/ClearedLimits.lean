module

public import Solution.FiniteResidues
public import Solution.LeadingPair

/-! # Recovering a fixed-grade numerator from a rational limit -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback
open CriticalFeedback.Dilation (grade grade_nat RGrade dilHom escape_poly limit_of_compact
  dilate_limit compact_poly coeffNorm_eq_zero)
open CriticalFeedback.Reflection

namespace FracLim
variable {u v : ℕ → RF} {f g : RF} {c : ℕ → ℝ} {d : ℕ}

theorem along {φ : ℕ → ℕ} (h : FracLim atTop u f) (hφ : Tendsto φ atTop atTop) :
    FracLim atTop (fun i => u (φ i)) f := by
  obtain ⟨p,q,P,Q,hp,hq,hn,he,hf⟩ := h
  exact ⟨_,_,_,_,hp.along hφ,hq.along hφ,hn,hφ.eventually he,hf⟩

theorem stretch {lam : ℝ} (h : FracLim atTop u f) (hl : lam ≠ 0) :
    FracLim atTop (fun i => Reflection.stretch lam (u i)) (Reflection.stretch lam f) := by
  obtain ⟨p,q,P,Q,hp,hq,hn,he,hf⟩ := h
  simp only [stretch_eq hl]
  refine ⟨_,_,_,_,dilate_limit (tendsto_const_nhds (x := lam)) hp,
    dilate_limit (tendsto_const_nhds (x := lam)) hq,?_,?_,?_⟩
  · exact dil_ne hl hn
  · filter_upwards [he] with i hi
    rw [hi,map_div₀,stretch_embed,stretch_embed]
  rw [hf,map_div₀,stretch_embed,stretch_embed]

theorem scalar_limit (h : FracLim atTop (fun i => scalar (c i)) f) :
    ∃ r, Tendsto c atTop (𝓝 r) ∧ f = scalar r := by
  obtain ⟨p,q,P,Q,hp,hq,hn,he,hf⟩ := h
  let j := Q.natDegree
  have hj : Q.coeff j ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hc : Tendsto c atTop (𝓝 (P.coeff j / Q.coeff j)) := by
    apply ((hp j).div (hq j) hj).congr'
    filter_upwards [he,(hq j).eventually_ne hj,hq.eventually_ne hn] with i hi hi' hi''
    have ht : p i = C (c i) * q i := embed_injective (by
      rw [map_mul,← scalar_eq];exact (div_eq_iff (embed_ne_zero.mpr hi'')).mp hi.symm)
    change (p i).coeff j / (q i).coeff j = _
    rw [ht,coeff_C_mul,mul_div_cancel_right₀ _ hi']
  exact ⟨_,hc,(show FracLim atTop (fun i => scalar (c i)) f from
    ⟨_,_,_,_,hp,hq,hn,he,hf⟩).unique (real hc)⟩

theorem scalar_multiple (hu : FracLim atTop u f) (hv : FracLim atTop v g) (hg : g ≠ 0)
    (he : ∀ i, u i = scalar (c i) * v i) : ∃ r, Tendsto c atTop (𝓝 r) := by
  have hn : ∀ᶠ i in atTop, v i ≠ 0 := by
    obtain ⟨p,q,P,Q,hp,hq,hQ,he',rfl⟩ := hv
    have hP : P ≠ 0 := fun h => hg (by rw [h,map_zero,zero_div])
    filter_upwards [he',hp.eventually_ne hP,hq.eventually_ne hQ] with i hi hi' hi''
    rw [hi]
    exact div_ne_zero (embed_ne_zero.mpr hi') (embed_ne_zero.mpr hi'')
  have ht : FracLim atTop (fun i => scalar (c i)) (f/g) := by
    apply (hu.div hv hg).congr
    filter_upwards [hn] with i hi
    rw [he,mul_div_cancel_right₀ _ hi]
  obtain ⟨r,hr,_⟩ := ht.scalar_limit
  exact ⟨r,hr⟩

theorem poly_limit {p : ℕ → RPoly} (h : FracLim atTop (fun i => embed (p i)) f)
    (hd : ∀ i, grade d (p i)) : ∃ P, PolyLimit d p P ∧ embed P = f := by
  have hb : ∃ B : ℝ, 0 < B ∧ ∀ i, coeffNorm (p i) ≤ B := by
    by_contra hh
    obtain ⟨φ,c,P,hφ,hc,hp,hn⟩ := escape_poly hd hh
    have he : embed P = algebraMap ℝ RF 0 * f := by
      apply (polynomial hp.coeffs).eq ((real hc).mul (h.along hφ.tendsto_atTop))
      exact Eventually.of_forall fun _ => by simp only [map_mul,embed_C]
    rw [map_zero,zero_mul,← map_zero embed] at he
    rw [embed_injective he] at hn
    exact zero_ne_one ((coeffNorm_eq_zero.mpr (rfl : (0:RPoly) = 0)).symm.trans hn)
  obtain ⟨B,hB,hb'⟩ := hb
  obtain ⟨φ,P,hφ,hp⟩ := compact_poly p hd hB hb'
  have he : embed P = f := (polynomial hp.coeffs).unique (h.along hφ.tendsto_atTop)
  refine ⟨P,limit_of_compact hd ⟨B,hB,hb'⟩ (fun ψ Q hψ hq => embed_injective ?_),he⟩
  exact ((polynomial hq.coeffs).unique (h.along hψ)).trans he.symm

theorem poly_closed (h : FracLim atTop u f) (hd : ∀ i, RGrade d (u i)) : RGrade d f := by
  choose p hp he using hd
  obtain ⟨P,hP,hf⟩ := (h.congr (Eventually.of_forall fun i => (he i).symm)).poly_limit hp
  exact ⟨P,grade_nat.mpr hP.1,hf⟩

theorem fixed (h : FracLim atTop u f) {b : RPoly} (hb : b ≠ 0) (hd : ∀ i, clears b d (u i)) :
    RFConverges b d u f := by
  choose p he hp using hd
  have ht := ((const atTop (embed b)).mul h).congr (Eventually.of_forall he)
  obtain ⟨P,hP,hf⟩ := ht.poly_limit (fun i => grade_nat.mpr (hp i))
  exact ⟨hb,p,P,he,hf.symm,hP⟩

end FracLim

namespace Reflection
variable {u : ℕ → RF} {f : RF} {d : ℕ} {b : RPoly}

theorem cleared_eq {p : RPoly} (he : embed b*f = embed p) : cleared b f = p := by
  rw [cleared,he]
  change (algebraMap RPoly RF p).num /ₘ (algebraMap RPoly RF p).denom = _
  rw [RatFunc.num_algebraMap,RatFunc.denom_algebraMap,divByMonic_one]

theorem clears.cleared (h : clears b d f) :
    embed b*f = embed (Reflection.cleared b f) ∧ (Reflection.cleared b f).natDegree ≤ d := by
  obtain ⟨p,he,hp⟩ := h
  rw [cleared_eq he];exact ⟨he,hp⟩

theorem RFConverges.frac (h : RFConverges b d u f) : FracLim atTop u f := by
  obtain ⟨hb,p,P,he,hf,hp⟩ := h
  refine ⟨p,fun _ => b,P,b,hp.coeffs,.const _ _,hb,Eventually.of_forall fun i => ?_,?_⟩
  · rw [← he,mul_div_cancel_left₀ _ (embed_ne_zero.mpr hb)]
  rw [← hf,mul_div_cancel_left₀ _ (embed_ne_zero.mpr hb)]

theorem RFConverges.cleared_limit (h : RFConverges b d u f) :
    PolyLimit d (fun i => cleared b (u i)) (cleared b f) := by
  obtain ⟨_,p,P,he,hf,hp⟩ := h
  rw [cleared_eq hf]
  exact hp.congr (Eventually.of_forall fun i => (cleared_eq (he i)).symm)

theorem RFConverges.eval (h : RFConverges b d u f) {x : ℝ} (hx : b.eval x ≠ 0) :
    Tendsto (fun i => value (u i) x) atTop (𝓝 (value f x)) := by
  obtain ⟨_,p,P,he,hf,hp⟩ := h
  have ht (r : RF) (q : RPoly) (eq : embed b*r = embed q) :
      value r x = q.eval x / b.eval x :=
    Val.actual ⟨q,b,hx,(eq_div_iff (embed_ne_zero.mpr (Val.denom hx))).mpr
      ((mul_comm _ _).trans eq),rfl⟩
  simp only [ht _ _ hf,fun i => ht _ _ (he i)]
  exact (hp.at_point x).div_const _

end Reflection
end CriticalFeedback
