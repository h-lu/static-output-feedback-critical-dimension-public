module

public import Solution.ShiftKernels

/-! # The three endpoint evaluations on the actual limiting covector -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n d k : ℕ} {U Z : Vec n} {V Y : ℕ → Vec n} {L : Submodule RPoly (Vec n)}
  {f : ℕ → RPoly} {p : RPoly}

theorem moduloLower.eval (h : moduloLower d L Y Z) (hl : L ≤ rowKer U) (hu : vlim k V U)
    (hf : CoeffTendsto atTop f p) (he : ∀ i, applyV (V i) (Y i) = f i) :
    applyV U Z = p := by
  obtain ⟨W,hw,hm⟩ := h
  have hz : applyV U (W-Z) = 0 := hl hm
  rw [applyV_sub,sub_eq_zero] at hz
  exact hz.symm.trans ((hu.apply hw).coeffs.unique hf (Eventually.of_forall he))

theorem moduloLower.zero (h : moduloLower d L Y Z) (hl : L ≤ rowKer U) (hu : vlim k V U)
    (he : ∀ i, applyV (V i) (Y i) = 0) : applyV U Z = 0 :=
  h.eval hl hu (CoeffTendsto.const _ 0) he

theorem evaluated_limit {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b)) (k : ℕ)
    (hf : CoeffTendsto atTop f p) :
    CoeffTendsto atTop (fun i => C (a i)*X^k*f i) (C b*X^k*p) :=
  ((CoeffTendsto.scalar ha).mul (CoeffTendsto.const _ _)).mul hf

variable {D : Size} {q : ℕ → ℝ} {x : ℕ → Sample (layout D)} {u : Bool}
  {v : Values (layout D)}

theorem Actual.evaluateF (h : Actual D u q x v) (hs : (layout D).valid) :
    applyV v.U (sqV v.Astar) = C v.α * J D 0 ∧
    applyV v.U (sqV v.Bstar) = X * C v.α * J D 0 := by
  let s := layout D
  have hl := (h.lower hs).1
  have hα := evaluated_limit h.values.2.2.1 s.f h.targetJ.coeffs
  obtain ⟨he,ho,_⟩ := endpointSymbols _ _ _ _ hs h.inputs
  rcases Nat.even_or_odd s.f with hf|hf
  · obtain ⟨ha,hb⟩ := he hf
    obtain ⟨hf',hn⟩ := f_even hs hf
    have hp : (ψ (nA s)).natDegree = s.f := by rw [(psi_monic _).2,hn,← hf']
    have hd : ((X-1)^2 * ψ (nA s-1)).natDegree = s.f := by rw [square_degree,hn,Nat.add_sub_cancel,hf'];ring
    have hm := (difference_monic.1.pow 2).mul (psi_monic (nA s-1)).1
    have he := ha.eval hl h.values.1 hα (fun i =>
      (full_apply (psi_monic _).1 hp (h.sample i).F).trans (h.sample i).J)
    have ho := hb.eval hl h.values.1 hα (fun i =>
      (full_apply hm hd (h.sample i).F).trans (h.sample i).J)
    rw [applyV_scaleV] at he ho
    constructor
    · apply mul_left_cancel₀ (pow_ne_zero s.f (X_ne_zero (R := ℝ)))
      rw [he];ring
    apply mul_left_cancel₀ (pow_ne_zero (s.f-1) (X_ne_zero (R := ℝ)))
    rw [ho,← mul_assoc _ (X*C v.α),← mul_assoc,← pow_succ,
      Nat.sub_add_cancel (show 1 ≤ s.f from hs.1)]
    ring
  obtain ⟨ha,hb⟩ := ho hf
  have hp : (ψ (nA s)).natDegree < s.f := by rw [(psi_monic _).2];have := (f_odd hf).1;omega
  have he := ha.zero hl h.values.1 (fun i => low_apply hp (h.sample i).F)
  have hh (i : ℕ) : applyV (covector s (q i) (x i))
      (action (q i) (X*ψ (nA s)) (x i).rows.F) = C (x i).α*X^s.f*(x i).J := by
    have ht := plus_eval (h.sample i) hs
    rw [plus,Nat.odd_iff.mp hf,ite_eq_right one_ne_zero] at ht
    exact ht
  have ho := hb.eval hl h.values.1 hα hh
  rw [halfPower,applyV_scaleV,applyV_sub,applyV_scaleV] at he
  rw [halfPower,applyV_scaleV,applyV_add,applyV_scaleV] at ho
  have hn : (C (1/2:ℝ) * X^(s.f-1) : RPoly) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ X_ne_zero)
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
  rw [hb,← two_mul,← mul_assoc,mul_right_comm _ _ 2,show (C (1/2:ℝ)*2 : RPoly) = 1 from by
    rw [← map_ofNat C 2,← map_mul];norm_num,one_mul,← mul_assoc,← pow_succ,
    Nat.sub_add_cancel hs.1] at ho
  have ha : applyV v.U (sqV v.Astar) = C v.α * J D 0 := by
    apply mul_left_cancel₀ (pow_ne_zero s.f (X_ne_zero (R := ℝ)))
    rw [ho];ring
  rw [ha] at hb
  exact ⟨ha,hb.trans (mul_assoc _ _ _).symm⟩

theorem Actual.evaluateG (h : Actual D u q x v) (hs : (layout D).valid) :
    applyV v.U (sqV v.Cstar + scaleV X (sqV v.Dstar)) = C v.β * W D 0 := by
  have he := (h.inputs.topG hs).eval (h.lower hs).2 h.values.1
    (evaluated_limit h.values.2.2.2 (layout D).g h.targetW.coeffs) (fun i => top_eval (h.sample i))
  rw [applyV_scaleV] at he
  apply mul_left_cancel₀ (pow_ne_zero (layout D).g (X_ne_zero (R := ℝ)))
  rw [he]
  ring

end CriticalFeedback.Dilation.Move
