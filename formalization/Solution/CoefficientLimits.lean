module

public import Solution.TwoNormalize

/-!
# Coefficientwise limits in fixed grade

The coefficient at any specified index is continuous through every drop
in degree. For a sequence of multiples of a fixed nonzero polynomial, a
single coefficient determines the scalar even at a zero limit.
-/

public section
noncomputable section
open Polynomial Filter Topology

namespace CriticalFeedback

@[expose] def CoeffTendsto {ι : Type} (l : Filter ι) (u : ι → RPoly) (f : RPoly) : Prop :=
  ∀ j, Tendsto (fun i => (u i).coeff j) l (𝓝 (f.coeff j))

variable {ι : Type} {l : Filter ι} {u v : ι → RPoly} {f g : RPoly} {d k : ℕ}

theorem Converges.coeffs (h : Converges l d u f) : CoeffTendsto l u f := h.2.2

namespace CoeffTendsto

theorem const (l : Filter ι) (f : RPoly) : CoeffTendsto l (fun _ => f) f :=
  fun _ => tendsto_const_nhds

theorem C_mul {a : ι → ℝ} {b : ℝ} (hu : CoeffTendsto l u f) (ha : Tendsto a l (𝓝 b)) :
    CoeffTendsto l (fun i => C (a i) * u i) (C b * f) := by
  intro j
  simp only [coeff_C_mul]
  exact ha.mul (hu j)

theorem add (hu : CoeffTendsto l u f) (hv : CoeffTendsto l v g) :
    CoeffTendsto l (fun i => u i + v i) (f + g) := by
  intro j
  simp only [coeff_add]
  exact (hu j).add (hv j)

theorem sub (hu : CoeffTendsto l u f) (hv : CoeffTendsto l v g) :
    CoeffTendsto l (fun i => u i - v i) (f - g) := by
  intro j
  simp only [coeff_sub]
  exact (hu j).sub (hv j)

theorem mul (hu : CoeffTendsto l u f) (hv : CoeffTendsto l v g) :
    CoeffTendsto l (fun i => u i * v i) (f * g) := by
  intro j
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun x _ => (hu x.1).mul (hv x.2)

theorem sum {α : Type} {s : Finset α} {u : ι → α → RPoly} {f : α → RPoly}
    (h : ∀ a ∈ s, CoeffTendsto l (fun i => u i a) (f a)) :
    CoeffTendsto l (fun i => ∑ a ∈ s, u i a) (∑ a ∈ s, f a) := by
  intro j
  simp only [finsetSum_coeff]
  exact tendsto_finsetSum _ fun a ha => h a ha j

theorem even (hu : CoeffTendsto l u f) :
    CoeffTendsto l (fun i => evenPart (u i)) (evenPart f) := by
  intro j
  simp only [coeff_evenPart]
  exact hu _

theorem odd (hu : CoeffTendsto l u f) :
    CoeffTendsto l (fun i => oddPart (u i)) (oddPart f) := by
  intro j
  simp only [coeff_oddPart]
  exact hu _

theorem square (hu : CoeffTendsto l u f) :
    CoeffTendsto l (fun i => sqSub (u i)) (sqSub f) := by
  intro j
  rcases Nat.even_or_odd j with ⟨r,hr⟩|⟨r,hr⟩
  · simp only [show j = 2*r by omega,coeff_sqSub_even]
    exact hu _
  · simp only [hr,coeff_sqSub_odd]
    exact tendsto_const_nhds

theorem dot (hu : CoeffTendsto l u f) (hv : CoeffTendsto l v g) (d : ℕ) :
    Tendsto (fun i => coeffDot d (u i) (v i)) l (𝓝 (coeffDot d f g)) :=
  tendsto_finsetSum _ fun j _ => (hu j).mul (hv j)

theorem line [l.NeBot] (hu : CoeffTendsto l u f) (hg : g ≠ 0)
    (he : ∀ᶠ i in l, ∃ c : ℝ, u i = C c * g) : ∃ c : ℝ, f = C c * g := by
  have hc : g.coeff g.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hg
  refine ⟨f.coeff g.natDegree / g.coeff g.natDegree,?_⟩
  ext j
  rw [coeff_C_mul]
  apply tendsto_nhds_unique (hu j)
  refine (((hu g.natDegree).div_const (g.coeff g.natDegree)).mul_const (g.coeff j)).congr' ?_
  filter_upwards [he] with i hi
  obtain ⟨c,hc'⟩ := hi
  simp only [hc',coeff_C_mul,mul_div_cancel_right₀ _ hc]

end CoeffTendsto

theorem exists_converges_of_coeffs [l.NeBot] (hd : ∀ᶠ i in l, (u i).natDegree ≤ d)
    {a : ℕ → ℝ} (ha : ∀ j, Tendsto (fun i => (u i).coeff j) l (𝓝 (a j))) :
    ∃ f, Converges l d u f := by
  let f : RPoly := ∑ j ∈ Finset.range (d+1), monomial j (a j)
  have hf : f.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ (fun i hi =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  refine ⟨f,hf,hd,fun j => ?_⟩
  by_cases hj : j ≤ d
  · have he : f.coeff j = a j := by
      rw [show f = ∑ i ∈ Finset.range (d+1), monomial i (a i) from rfl, finsetSum_coeff,
        Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
      · simp
      · intro i _ hn
        simp [coeff_monomial,hn]
    rw [he]
    exact ha j
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd] with i hi
    exact (coeff_eq_zero_of_natDegree_lt (by omega : (u i).natDegree < j)).symm

theorem bounded_coeffs (hd : f.natDegree ≤ d) (hu : coeffDot d f f ≤ 1) (j : ℕ) :
    f.coeff j ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hj : j ≤ d
  · have h := (Finset.single_le_sum (f := fun i => f.coeff i * f.coeff i)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans hu
    exact ⟨by nlinarith,by nlinarith⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j)]
    simp

theorem compact_coefficients {α : Type} [Countable α] (d : α → ℕ) (u : ℕ → α → RPoly)
    (hd : ∀ n j, (u n j).natDegree ≤ d j)
    (hu : ∀ n j, coeffDot (d j) (u n j) (u n j) ≤ 1) :
    ∃ (φ : ℕ → ℕ) (f : α → RPoly), StrictMono φ ∧
      ∀ j, PolyLimit (d j) (fun n => u (φ n) j) (f j) := by
  let x (n : ℕ) (a : α × ℕ) := (u n a.1).coeff a.2
  have hc : IsCompact {v : α × ℕ → ℝ | ∀ a, v a ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨b,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := x)
    (fun n a => bounded_coeffs (hd n _) (hu n _) a.2)
  have he (j : α) : ∃ f, PolyLimit (d j) (fun n => u (φ n) j) f :=
    exists_converges_of_coeffs (Eventually.of_forall fun _ => hd _ _)
      (a := fun i => b (j,i)) (fun i => tendsto_pi_nhds.mp ht (j,i))
  choose f hf using he
  exact ⟨φ,f,hφ,hf⟩

end CriticalFeedback
