module

public import Solution.MiddleBlock

/-! # Continuous polynomial substitution through degree drops -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback

variable {ι : Type} {l : Filter ι} {u v : ι → RPoly} {a b : RPoly} {d : ℕ}

theorem CoeffTendsto.congr (h : CoeffTendsto l u a) (e : u =ᶠ[l] v) :
    CoeffTendsto l v a := fun _ => (h _).congr' (e.mono fun i hi => by rw [hi])

theorem CoeffTendsto.pow (h : CoeffTendsto l u a) (j : ℕ) :
    CoeffTendsto l (fun i => (u i)^j) (a^j) := by
  induction j with
  | zero => simp only [pow_zero];exact CoeffTendsto.const _ _
  | succ j ih => simp only [pow_succ];exact ih.mul h

theorem CoeffTendsto.scalar {x : ι → ℝ} {z : ℝ} (h : Tendsto x l (𝓝 z)) :
    CoeffTendsto l (fun i => C (x i)) (C z) := by
  simpa only [mul_one] using (CoeffTendsto.const l 1).C_mul h

theorem Converges.substitute (h : Converges l d u a) (g : CoeffTendsto l v b) :
    CoeffTendsto l (fun i => (u i).comp (v i)) (a.comp b) := by
  have he (p r : RPoly) (hp : p.natDegree ≤ d) :
      p.comp r = ∑ j ∈ Finset.range (d+1), C (p.coeff j) * r^j := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
    simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp]
  rw [he _ _ h.1]
  refine (CoeffTendsto.sum (u := fun i j => C ((u i).coeff j)*(v i)^j)
    (fun j _ => (g.pow j).C_mul (h.coeffs j))).congr ?_
  exact h.2.1.mono fun _ hi => (he _ _ hi).symm

theorem FracLim.neg {x : ι → RF} {r : RF} (h : FracLim l x r) :
    FracLim l (fun i => -(x i)) (-r) := by
  simpa only [neg_one_mul] using (FracLim.const l (-1)).mul h

theorem FracLim.sub {x y : ι → RF} {r s : RF} (h : FracLim l x r) (g : FracLim l y s) :
    FracLim l (fun i => x i - y i) (r-s) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

namespace Dilation

theorem φ_limit {q c : ι → ℝ} {x y : ℝ} (hq : Tendsto q l (𝓝 x))
    (hc : Tendsto c l (𝓝 y)) (j : ℕ) :
    CoeffTendsto l (fun i => φ (q i) (c i) j) (φ x y j) :=
  (CoeffTendsto.scalar hc).add (((CoeffTendsto.const l X).sub
    (CoeffTendsto.scalar hc)).C_mul (hq.pow j))

theorem twist_limit {q c : ι → ℝ} {x y : ℝ} (hq : Tendsto q l (𝓝 x))
    (hc : Tendsto c l (𝓝 y)) (hn : ∀ i, q i ≠ 0) (hx : x ≠ 0)
    (j : ℕ) (h : Converges l d u a) :
    FracLim l (fun i => twist (q i) (c i) j (embed (u i))) (twist x y j (embed a)) := by
  simp only [fun i => twist_embed (hn i),twist_embed hx]
  exact FracLim.polynomial (h.substitute (φ_limit hq hc _))

variable {q c : ℕ → ℝ}

theorem approach.twist (h : approach q c) {u : ℕ → RPoly} (hu : PolyLimit d u a) (j : ℕ) :
    FracLim atTop (fun i => Dilation.twist (q i) (c i) j (embed (u i)))
      (Dilation.twist (-1) 0 j (embed a)) :=
  twist_limit h.2.1 h.2.2 (fun i => (h.1 i).1.ne) (by norm_num) j hu

theorem approach.flip (h : approach q c) {u : ℕ → RPoly} (hu : PolyLimit d u a) :
    FracLim atTop (fun i => twisted (h.1 i).1.ne (c i) 1 (embed (u i))) (flipHom (embed a)) := by
  simpa only [fun i => twist_eq (h.1 i).1.ne,reflect_twist] using h.twist hu 1

theorem approach.variable (h : approach q c) :
    FracLim atTop (fun i => twisted (h.1 i).1.ne (c i) 1 Bridge.t) (flipHom Bridge.t) :=
  h.flip (d := 1) (u := fun _ => X) (a := X)
    ⟨by simp,Eventually.of_forall fun _ => by simp,CoeffTendsto.const _ _⟩

end Dilation
end CriticalFeedback
