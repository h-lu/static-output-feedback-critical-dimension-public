module

public import Solution.Signals

/-! # Applying the coefficient multipliers to polynomial rows of fixed grade -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n d π l j k : ℕ} {q : ℕ → ℝ} {p : ℝ → RPoly} {Y : ℕ → Vec n}
  {E O : Vec n} {a b c r : ℝ} {L : Submodule RPoly (Vec n)}

@[expose] def Band (d : ℕ) (q : ℕ → ℝ) (Y : ℕ → Vec n) (π l : ℕ) (a : ℝ) (E : Vec n) :=
  vlim d (fun i => scaleV (C a) (scaleV (C (δ (q i)^l)) (part π (Y i)))) E

theorem action_grade {q : ℝ} {p : RPoly} {Z : Vec n} (h : gradeV d Z) :
    gradeV d (action q p Z) := by
  refine gradeV_nat.mpr fun i => natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [action_coeff,coeff_eq_zero_of_natDegree_lt ((gradeV_nat.mp h i).trans_lt hk),mul_zero]

theorem Signal.limit (hp : Signal π p l j c) (hπ : π ≤ 1)
    (ht : Tendsto q atTop (𝓝 (-1))) (hv : ∀ i, validQ (q i))
    (hg : ∀ i, gradeV d (Y i)) (h : Band d q Y π l a E) (ha : a ≠ 0) :
    vlim d (fun i => part π (action (q i) (p (q i)) (Y i)))
      (scaleV (C (c/a)) (indexPower π E j)) := by
  intro t
  apply CoeffTendsto.in_grade
  · intro u
    let k := 2*u+π
    have hk : k%2 = π := by unfold k;omega
    have hw := (((hp _ hk).comp (limit_punctured ht hv)).div_const a).mul ((h t).coeffs u)
    change Tendsto _ _ (𝓝 ((C (c/a)*indexPower π E j t).coeff u))
    rw [coeff_C_mul,indexPower_coeff,← mul_assoc,div_mul_eq_mul_div]
    apply hw.congr'
    refine Eventually.of_forall fun i => ?_
    change ((p (q i)).eval ((q i)^k) / δ (q i)^l / a) *
      (C a * (C (δ (q i)^l) * parity π (Y i t))).coeff u =
        (parity π (action (q i) (p (q i)) (Y i) t)).coeff u
    rw [coeff_C_mul,coeff_C_mul,coeff_parity hπ,coeff_parity hπ,action_coeff]
    unfold k
    field_simp [ha,(hv i).delta]
  exact Eventually.of_forall fun i =>
    (grade_nat.mp (((action_grade (q := q i) (p := p (q i)) (hg i)).part π) t)).trans
      (Nat.div_le_self _ _)

theorem action_parts_limit
    (hg : ∀ i, gradeV d (Y i))
    (he : vlim d (fun i => part 0 (action (q i) (p (q i)) (Y i))) E)
    (ho : vlim d (fun i => part 1 (action (q i) (p (q i)) (Y i))) O) :
    vlim d (fun i => action (q i) (p (q i)) (Y i)) (sqV E + scaleV X (sqV O)) :=
  ((he.square.add (ho.square.mul (Converges.constant X))).congr
    (fun i => (parts_vec (action (q i) (p (q i)) (Y i))).symm)).regrade
      (fun i => action_grade (hg i))

@[expose] def peak (π j : ℕ) (r : ℝ) (E : Vec n) :=
  scaleV (C (r*2^j)*X^(2*j+π)) (sqV (deriv E j))

theorem peak_lower (π j : ℕ) (r : ℝ) (E : Vec n) :
    scaleV (X^π) (sqV (scaleV (C r) (indexPower π E j))) - peak π j r E ∈ below E j := by
  have ht := scale_mem (indexPower_lower π E j) (X^π*C r)
  convert ht using 1
  funext i
  simp only [Pi.sub_apply,peak,scaleV,sqV,Function.comp_apply,sqSub_mul,sqSub_C,map_mul,pow_add]
  ring

theorem symbolic_limit {m : ℕ}
    (ht : Tendsto q atTop (𝓝 (-1))) (hv : ∀ i, validQ (q i)) (hg : ∀ i, gradeV d (Y i))
    (he : Band d q Y 0 l a E) (ho : Band d q Y 1 m b O) (ha : a ≠ 0) (hb : b ≠ 0)
    (fe : Signal 0 p l j c) (fo : Signal 1 p m k r)
    (le : below E j ≤ L) (lo : below O k ≤ L) :
    moduloLower d L (fun i => action (q i) (p (q i)) (Y i))
      (peak 0 j (c/a) E + peak 1 k (r/b) O) := by
  have h₀ := fe.limit (by decide) ht hv hg he ha
  have h₁ := fo.limit (by decide) ht hv hg ho hb
  refine ⟨_,action_parts_limit hg h₀ h₁,?_⟩
  have h := L.add_mem (le (peak_lower 0 j (c/a) E)) (lo (peak_lower 1 k (r/b) O))
  rwa [pow_zero,scaleV_one,pow_one,sub_add_sub_comm] at h

theorem moduloLower.congr {P Q : Vec n} (h : moduloLower d L Y P) (he : P = Q) :
    moduloLower d L Y Q := he ▸ h

theorem peak_apply (π j : ℕ) (r : ℝ) (E : Vec n) (i : Fin n) :
    peak π j r E i = C (r*2^j) * X^(2*j+π) * sqV (deriv E j) i := rfl

@[simp] theorem peak_zero (π j : ℕ) (E : Vec n) : peak π j 0 E = 0 := by
  simp [peak]

end CriticalFeedback.Dilation.Move
