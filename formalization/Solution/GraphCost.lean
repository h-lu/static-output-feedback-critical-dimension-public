module

public import Solution.GraphIndices

/-! # The exact change in grade when a Hankel minor replaces pivot rows -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation

variable {d : Size} {l : Block} {j : ℕ}

theorem ν_change (a b j : ℕ) (h : j ≤ b) :
    (ν (a+j) (b-j) : ℤ) = ν a b + (a:ℤ)*j - (b:ℤ)*j + (j:ℤ)^2 := by
  unfold ν
  push_cast
  have h₁ := choose2_cast (a+j)
  have h₂ := choose2_cast (b-j)
  rw [Nat.cast_add] at h₁
  rw [Nat.cast_sub h] at h₂
  linarith [choose2_cast a,choose2_cast b]

theorem replacement_cost (hl : l.ok d) (I : Fin j → Fin l.r) {J : Fin j → Fin l.r}
    (hj : StrictMono J) :
    ((∑ y, (minorOrder hl I J y).val : ℕ):ℤ) - ν (l.i+j) (d.m-l.i-j) =
      (∑ s, ((I s).val : ℤ)) + (∑ s, ((J s).val : ℤ)) - (j:ℤ)*(j-1:ℤ) := by
  have he := replaced_inj hl hj
  have hu := sum_changed (fun y => (minorOrder hl I J y).val)
    (fun y => (prefixOrder d l y).val) he (fun i hn => by
      rw [minorOrder,Function.extend_apply' _ _ _ hn])
  rw [prefix_order_sum hl] at hu
  have hv := hl.bounds
  have hle : j ≤ d.m-l.i := (show j ≤ l.r from by
    simpa using Fintype.card_le_of_injective J hj.injective).trans hv.2.1
  have h := congrArg (Nat.cast : ℕ → ℤ) hu
  have h₁ (s : Fin j) : ((prefixOrder d l (replaced hl J s)).val:ℤ) =
      ((d.m-l.i:ℕ):ℤ) - 1 - (J s).val := by
    change ((if d.m-1-(J s).val < l.i then d.m-1-(J s).val else d.m-1-(J s).val-l.i : ℕ) : ℤ) = _
    rw [ite_eq_right (by omega)]
    omega
  have h₂ (s : Fin j) : ((minorOrder hl I J (replaced hl J s)).val : ℤ) =
      (l.i:ℤ) + (I s).val := by
    rw [minorOrder,he.extend_apply]
    simp
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sum (f := fun s =>
    (prefixOrder d l (replaced hl J s)).val),Nat.cast_sum (f := fun s =>
      (minorOrder hl I J (replaced hl J s)).val)] at h
  simp only [h₁,h₂,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [ν_change _ _ _ hle]
  linarith

@[expose] def minorIndex (hl : l.ok d) (I J : Fin j → Fin l.r) (y : Fin d.m) :=
  slot (minorList hl J y) (minorOrder hl I J y)

theorem minor_grade {q c : ℝ} {e : ℕ → ℝ} {H : ℕ → Generators d.m}
    {ω : Blade (d.N+d.N) d.m} (hd : d.valid) (hl : l.ok d)
    (hh : ∀ n, paired d.D d.dG (H n)) (hw : stackLimit d q c e H ω)
    (I : Fin j → Fin l.r) {J : Fin j → Fin l.r} (hj : StrictMono J) :
    grade (gradeBound d ((l.i:ℤ)+j-d.a)
      ((∑ s, ((I s).val : ℤ)) + (∑ s, ((J s).val : ℤ)) - (j:ℤ)*(j-1:ℤ)))
        (ω (minorIndex hl I J)) := by
  obtain ⟨hk,hl'⟩ := replacement_size hl hj
  have ht := hw.grade hd hh _ (minorOrder hl I J) hk hl'
  rw [replacement_cost hl I hj,Nat.cast_add] at ht
  exact ht

end CriticalFeedback.Dilation
