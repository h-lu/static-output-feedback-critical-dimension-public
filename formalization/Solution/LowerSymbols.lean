module

public import Solution.MonicSymbols

/-! # Lower derivatives from finite shift ranges -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n d l m j k t π : ℕ} {q : ℕ → ℝ} {Y : ℕ → Vec n} {a b c r : ℝ}
  {E O : Vec n} {p : ℝ → RPoly} {L : Submodule RPoly (Vec n)}

@[expose] def padded (t m : ℕ) (p : RPoly) (q : ℝ) := C (δ q^m) * (X^t*p)

theorem Signal.pad {f : RPoly} (h : Signal π (fun _ => f) l j c) (t m : ℕ) :
    Signal π (padded t m f) (l+m) j (((-1)^π)^t*c) := by
  have hs := ((signal_delta π).pow m).prod (((signal_X π).pow t).prod h)
  unfold padded
  simpa only [map_pow,zero_mul,one_mul,zero_add,one_pow,Nat.add_comm m l] using hs

theorem below_le_iff : below E k ≤ L ↔ ∀ j < k, sqV (deriv E j) ∈ L := by
  refine ⟨fun h _ hj => h (below_mem _ hj),fun h => Submodule.span_le.mpr ?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact h j hj

theorem below_succ (h : below E k ≤ L) (ht : sqV (deriv E k) ∈ L) :
    below E (k+1) ≤ L := by
  apply below_le_iff.mpr
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
  · exact below_le_iff.mp h j hj
  exact ht

@[expose] def cancels (L : Submodule RPoly (Vec n)) : Prop :=
  ∀ (p : RPoly) (Z : Vec n), p ≠ 0 → scaleV p Z ∈ L → Z ∈ L

theorem cancels.peak (h : cancels L) (hc : c ≠ 0) (he : Move.peak π j c E ∈ L) :
    sqV (deriv E j) ∈ L :=
  h _ _ (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hc (by positivity)))
    (pow_ne_zero _ X_ne_zero)) he

theorem cancels.both (h : cancels L) (ha : E+O ∈ L) (hb : E-O ∈ L) : E ∈ L ∧ O ∈ L := by
  have he : scaleV 2 E = E+O+(E-O) := by
    funext i
    simp only [scaleV,Pi.add_apply,Pi.sub_apply]
    ring
  have ho : scaleV 2 O = E+O-(E-O) := by
    funext i
    simp only [scaleV,Pi.add_apply,Pi.sub_apply]
    ring
  exact ⟨h 2 E (by norm_num) (he.symm ▸ L.add_mem ha hb),
    h 2 O (by norm_num) (ho.symm ▸ L.sub_mem ha hb)⟩

theorem peak_neg (π j : ℕ) (c : ℝ) (E : Vec n) : peak π j (-c) E = -peak π j c E := by
  funext i
  simp [peak_apply]

/-- All converging combinations supported in the indicated shift range land in L. -/
@[expose] def shiftRange (d : ℕ) (q : ℕ → ℝ) (Y : ℕ → Vec n) (L : Submodule RPoly (Vec n))
    (t k : ℕ) : Prop :=
  ∀ (p : ℝ → RPoly) (Z : Vec n), (∀ q, (p q).natDegree ≤ k ∧ (0 < t → (p q).coeff 0 = 0)) →
    vlim d (fun i => action (q i) (p (q i)) (Y i)) Z → Z ∈ L

theorem shiftRange.use {f : RPoly} {u : ℕ} {Z : Vec n}
    (h : shiftRange d q Y L t k) (ht : t ≤ u) (hd : u+f.natDegree ≤ k)
    (hz : moduloLower d L (fun i => action (q i) (padded u m f (q i)) (Y i)) Z) :
    Z ∈ L := by
  obtain ⟨A,hA,he⟩ := hz
  have ha := h _ _ (fun q => show (padded u m f q).natDegree ≤ k ∧ _ from by
    constructor
    · apply (natDegree_C_mul_le _ _).trans
      apply natDegree_mul_le.trans
      rw [natDegree_X_pow]
      exact hd
    intro hp
    simp [padded,coeff_zero_eq_eval_zero,zero_pow (by omega : u ≠ 0)]) hA
  simpa only [sub_sub_cancel] using L.sub_mem ha he

theorem Bands.lower_equal (h : Bands d q Y m m a b E O)
    (hs : shiftRange d q Y L t k) (hc : cancels L) (hl : l ≤ m) (hk : 2*l+t ≤ k+1) :
    below E l ≤ L ∧ below O l ≤ L := by
  induction l with
  | zero => simp [below_zero]
  | succ l ih =>
    obtain ⟨he,ho⟩ := ih (by omega) (by omega)
    let e := m-l
    have h₀ (u : ℕ) : Signal 0 (padded u e (ψ l)) m l 1 := by
      simpa only [e,Nat.add_sub_of_le (by omega : l ≤ m),pow_zero,one_pow,mul_one] using
        (signal_ψ 0 l).pad u e
    have h₁ (u : ℕ) : Signal 1 (padded u e (ψ l)) m l ((-1)^u) := by
      simpa only [e,Nat.add_sub_of_le (by omega : l ≤ m),pow_one,mul_one] using
        (signal_ψ 1 l).pad u e
    have ha := hs.use (le_refl _) (by rw [(psi_monic _).2];omega)
      (h.effect (h₀ t) (h₁ t) he ho)
    have hb := hs.use (Nat.le_succ _) (by rw [(psi_monic _).2];omega)
      (h.effect (h₀ (t+1)) (h₁ (t+1)) he ho)
    rw [pow_succ,mul_neg_one,neg_div,peak_neg,← sub_eq_add_neg] at hb
    obtain ⟨ha,hb⟩ := hc.both ha hb
    exact ⟨below_succ he (hc.peak (div_ne_zero one_ne_zero h.left) ha),
      below_succ ho (hc.peak (div_ne_zero (pow_ne_zero _ (by norm_num)) h.right) hb)⟩

theorem square_degree (j : ℕ) : ((X-1)^2*ψ j).natDegree = 2+2*j := by
  rw [(difference_monic.1.pow _).natDegree_mul (psi_monic j).1,natDegree_pow,
    difference_monic.2,mul_one,(psi_monic j).2]

theorem Bands.lower_even (h : Bands d q Y (m+1) m a b E O)
    (hs : shiftRange d q Y L t k) (hc : cancels L) (hl : l ≤ m+1) (hk : 2*l+t ≤ k+2) :
    below E l ≤ L := by
  induction l with
  | zero => simp [below_zero]
  | succ l ih =>
    have he := ih (by omega) (by omega)
    have h₀ : Signal 0 (padded t (m+1-l) (ψ l)) (m+1) l 1 := by
      simpa only [Nat.add_sub_of_le (by omega : l ≤ m+1),pow_zero,one_pow,mul_one] using
        (signal_ψ 0 l).pad t (m+1-l)
    have h₁ := ((signal_ψ 1 l).pad t (m+1-l)).vanish (by omega : m < l+(m+1-l)) 0
    have ha := hs.use (le_refl _) (by rw [(psi_monic _).2];omega)
      (h.effect h₀ h₁ he (by simp [below_zero]))
    rw [zero_div,peak_zero,add_zero] at ha
    exact below_succ he (hc.peak (div_ne_zero one_ne_zero h.left) ha)

theorem Bands.lower_odd (h : Bands d q Y (m+1) m a b E O)
    (hs : shiftRange d q Y L t k) (hc : cancels L) (hl : l ≤ m) (hk : 2*l+t ≤ k) :
    below O l ≤ L := by
  induction l with
  | zero => simp [below_zero]
  | succ l ih =>
    have ho := ih (by omega) (by omega)
    have h₀ := ((square_even l).pad t (m-l)).vanish (by omega : m+1 < l+2+(m-l)) 0
    have h₁ : Signal 1 (padded t (m-l) ((X-1)^2*ψ l)) m l ((-1)^t*4) := by
      simpa only [Nat.add_sub_of_le (by omega : l ≤ m),pow_one] using
        (square_odd l).pad t (m-l)
    have ha := hs.use (le_refl _) (by rw [square_degree];omega)
      (h.effect h₀ h₁ (by simp [below_zero]) ho)
    rw [zero_div,peak_zero,zero_add] at ha
    exact below_succ ho (hc.peak (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (by norm_num)) h.right) ha)

end CriticalFeedback.Dilation.Move
