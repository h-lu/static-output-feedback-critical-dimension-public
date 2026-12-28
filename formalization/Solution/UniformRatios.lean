module

public import Solution.WeightedMoments

/-! # Uniform comparisons by normalization in fixed grades -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {ι : Type} {n d : ℕ}

theorem uniform_ratio (f g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ x : ℕ → ι, (∀ i, 0 < f (x i)) →
      Tendsto (fun i => g (x i)/f (x i)) atTop (𝓝 0) → False) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, f i ≤ B*g i := by
  by_contra! hn
  choose x hx using fun k : ℕ => hn _ (Nat.cast_add_one_pos k)
  have hp (k) : 0 < f (x k) :=
    (mul_nonneg (Nat.cast_add_one_pos k).le (hg _)).trans_lt (hx k)
  apply h x hp
  apply squeeze_zero (fun i => div_nonneg (hg _) (hp _).le) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro i
  rw [div_le_div_iff₀ (hp i) (Nat.cast_add_one_pos i),one_mul,mul_comm]
  exact (hx _).le

theorem uniform_bound (f : ι → ℝ) (h : ∀ x : ℕ → ι, (∀ i, 0 < f (x i)) →
    Tendsto (fun i => (f (x i))⁻¹) atTop (𝓝 0) → False) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, f i ≤ B := by
  simpa only [one_div,mul_one] using uniform_ratio f (fun _ => 1) (fun _ => zero_le_one)
    (fun x hp ht => h x hp (by simpa only [one_div] using ht))

theorem compact_bound (f : ι → ℝ)
    (h : ∀ x : ℕ → ι, ∃ (φ : ℕ → ℕ) (r : ℝ), StrictMono φ ∧
      Tendsto (fun i => f (x (φ i))) atTop (𝓝 r)) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, f i ≤ B := by
  apply uniform_bound
  intro x hp ht
  obtain ⟨φ,r,hφ,hr⟩ := h x
  have he := (ht.comp hφ.tendsto_atTop).mul hr
  rw [zero_mul] at he
  exact zero_ne_one (tendsto_nhds_unique he
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (inv_mul_cancel₀ (hp (φ i)).ne').symm)))

theorem compact_unit {y : ℕ → Vec n} (hg : ∀ i, gradeV d (y i))
    (hp : ∀ i, 0 < normV (y i)) :
    ∃ (φ : ℕ → ℕ) (Y : Vec n), StrictMono φ ∧
      vlim d (fun i => scaleV (C (normV (y (φ i)))⁻¹) (y (φ i))) Y ∧ normV Y = 1 := by
  have he (i) : normV (scaleV (C (normV (y i))⁻¹) (y i)) = 1 := by
    rw [normV_scale,abs_inv,abs_of_pos (hp _),inv_mul_cancel₀ (hp _).ne']
  obtain ⟨φ,Y,hφ,hY⟩ := normV_compact zero_lt_one (fun i => (hg i).scale _)
    (fun i => (he i).le)
  exact ⟨φ,Y,hφ,hY,hY.unit (fun i => he _)⟩

theorem compact_scaled {p : ℕ → RPoly} {a : ℕ → ℝ} (hg : ∀ i, grade d (p i))
    (hp : ∀ i, 0 < a i) (hb : ∀ i, coeffNorm (p i) ≤ a i) :
    ∃ (φ : ℕ → ℕ) (P : RPoly), StrictMono φ ∧
      PolyLimit d (fun i => C (a (φ i))⁻¹ * p (φ i)) P :=
  compact_poly (fun i => C (a i)⁻¹ * p i) (fun i => (hg i).scale _) zero_lt_one fun i => by
    rw [coeffNorm_scale,abs_inv,abs_of_pos (hp _),inv_mul_le_iff₀ (hp _),mul_one];exact hb i

namespace Move

/-- A member of the family over which all subsequent constants must be uniform. -/
structure Family (d : Size) where
  γ : ℝ
  z : SecondData (layout d)
  b : RPoly
  c : RPoly
  e : RPoly
  lim : second d γ false z
  col : columns d z.v b c e

variable {D : Size}

theorem Family.grades (a : Family D) :
    grade (ell D) a.b ∧ grade (ell D) a.c ∧ grade (ell D) a.e :=
  ⟨a.col.1.mono (by omega),a.col.2.1.mono (by omega),a.col.2.2.1.mono (by omega)⟩

theorem Family.linear (a : Family D) :
    if D.e = 1 then a.b+a.c = Q D else a.c+X*a.b = Q D := by
  have h := a.col.2.2.2
  have hb := a.lim.unitScalars.2
  split
  next ho => rw [ite_eq_left ho] at h;simpa only [hb,map_one,one_mul] using h.2.2.2.2
  next ho => rw [ite_eq_right ho] at h;simpa only [hb,map_one,one_mul] using h.2.2.2.2

theorem Family.node (a : Family D) (hd : D.valid) (hm : D.moving) {w : Fin (ell D) → ℝ}
    (hw : nodes D w) (i : Fin (ell D)) :
    let t := w i
    if D.e = 1 then a.b.eval t * a.c.eval t = -t * a.e.eval t ^ 2 ∧
      a.b.eval t+a.c.eval t = (Q D).eval t
    else a.b.eval t * a.c.eval t = -a.e.eval t ^ 2 ∧
      a.c.eval t+t*a.b.eval t = (Q D).eval t := by
  have he := a.col.node a.lim hd hm (reducedForms D hd hm _ _ a.lim).2.2.1 hw i
  simpa only [a.lim.unitScalars.2,one_mul] using he

end Move
end CriticalFeedback.Dilation
