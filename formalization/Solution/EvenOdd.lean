module

public import Support.Two
public import Mathlib.Algebra.Polynomial.Expand

/-! Fixed coefficients and descent along the square map. -/

public section
noncomputable section
open Polynomial

namespace CriticalFeedback

theorem coeff_sample (f : RPoly) (a : ℕ → ℕ) (ha : ∀ i, i ≤ a i) (i : ℕ) :
    (∑ j ∈ Finset.range (f.natDegree+1), monomial j (f.coeff (a j))).coeff i =
      f.coeff (a i) := by
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [coeff_monomial, h]
  · intro hi
    have hn : f.natDegree < a i := by
      rw [Finset.mem_range] at hi
      have := ha i
      omega
    simp [coeff_eq_zero_of_natDegree_lt hn]

@[simp] theorem coeff_evenPart (f : RPoly) (i : ℕ) :
    (evenPart f).coeff i = f.coeff (2*i) :=
  coeff_sample f (fun j => 2*j) (by intro; omega) i

@[simp] theorem coeff_oddPart (f : RPoly) (i : ℕ) :
    (oddPart f).coeff i = f.coeff (2*i+1) :=
  coeff_sample f (fun j => 2*j+1) (by intro; omega) i

theorem evenPart_degree (f : RPoly) : (evenPart f).natDegree ≤ f.natDegree / 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_evenPart, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem oddPart_degree (f : RPoly) : (oddPart f).natDegree ≤ (f.natDegree-1) / 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_oddPart, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem sqSub_injective : Function.Injective sqSub := expand_injective (by decide : 0 < 2)
@[simp] theorem sqSub_zero : sqSub 0 = 0 := map_zero (expand ℝ 2)
@[simp] theorem sqSub_one : sqSub 1 = 1 := map_one (expand ℝ 2)
@[simp] theorem sqSub_eq_zero {f : RPoly} : sqSub f = 0 ↔ f = 0 :=
  ⟨fun h => sqSub_injective (h.trans sqSub_zero.symm),by rintro rfl; exact sqSub_zero⟩
@[simp] theorem sqSub_C (c : ℝ) : sqSub (C c) = C c := C_comp
@[simp] theorem sqSub_X : sqSub X = X ^ 2 := X_comp
@[simp] theorem sqSub_add (a b : RPoly) : sqSub (a+b) = sqSub a + sqSub b :=
  map_add (expand ℝ 2) a b
@[simp] theorem sqSub_sub (a b : RPoly) : sqSub (a-b) = sqSub a - sqSub b :=
  map_sub (expand ℝ 2) a b
@[simp] theorem sqSub_mul (a b : RPoly) : sqSub (a*b) = sqSub a * sqSub b :=
  map_mul (expand ℝ 2) a b
@[simp] theorem sqSub_pow (a : RPoly) (n : ℕ) : sqSub (a^n) = sqSub a ^ n :=
  map_pow (expand ℝ 2) a n
@[simp] theorem sqSub_degree (a : RPoly) : (sqSub a).natDegree = a.natDegree * 2 :=
  natDegree_expand _ _

@[simp] theorem coeff_sqSub_even (f : RPoly) (i : ℕ) : (sqSub f).coeff (2*i) = f.coeff i :=
  coeff_expand_mul' (by decide : 0 < 2) f i

@[simp] theorem coeff_sqSub_odd (f : RPoly) (i : ℕ) : (sqSub f).coeff (2*i+1) = 0 := by
  change (expand ℝ 2 f).coeff _ = _
  rw [coeff_expand (by decide : 0 < 2), ite_eq_right (by omega)]

@[simp] theorem coeff_X_sqSub_even (f : RPoly) (i : ℕ) : (X * sqSub f).coeff (2*i) = 0 := by
  cases i with
  | zero => simp
  | succ i => rw [show 2 * (i+1) = 2*i+1+1 by omega,coeff_X_mul,coeff_sqSub_odd]

theorem parts_ext {f g : RPoly} (he : ∀ i, f.coeff (2*i) = g.coeff (2*i))
    (ho : ∀ i, f.coeff (2*i+1) = g.coeff (2*i+1)) : f = g := by
  ext i
  rcases Nat.even_or_odd i with ⟨j,hj⟩|⟨j,hj⟩
  · rw [show i = 2*j by omega, he]
  · rw [hj,ho]

theorem parts_eq (f : RPoly) : f = sqSub (evenPart f) + X * sqSub (oddPart f) :=
  parts_ext (fun i => by rw [coeff_add,coeff_sqSub_even,coeff_evenPart,
    coeff_X_sqSub_even, add_zero]) (fun i => by rw [coeff_add,coeff_sqSub_odd,
      coeff_X_mul,coeff_sqSub_even,coeff_oddPart,zero_add])

theorem evenOddIdentities : EvenOddIdentities :=
  fun f => ⟨parts_eq f,fun i => ⟨coeff_evenPart f i,coeff_oddPart f i⟩⟩

@[simp] theorem evenPart_add (a b : RPoly) : evenPart (a+b) = evenPart a + evenPart b := by
  ext i; simp
@[simp] theorem oddPart_add (a b : RPoly) : oddPart (a+b) = oddPart a + oddPart b := by
  ext i; simp
@[simp] theorem evenPart_sub (a b : RPoly) : evenPart (a-b) = evenPart a - evenPart b := by
  ext i; simp
@[simp] theorem oddPart_sub (a b : RPoly) : oddPart (a-b) = oddPart a - oddPart b := by
  ext i; simp
@[simp] theorem evenPart_C_mul (c : ℝ) (a : RPoly) : evenPart (C c * a) = C c * evenPart a := by
  ext i; simp
@[simp] theorem oddPart_C_mul (c : ℝ) (a : RPoly) : oddPart (C c * a) = C c * oddPart a := by
  ext i; simp
@[simp] theorem evenPart_zero : evenPart 0 = 0 := by ext; simp
@[simp] theorem oddPart_zero : oddPart 0 = 0 := by ext; simp
@[simp] theorem evenPart_sqSub (f : RPoly) : evenPart (sqSub f) = f := by
  ext i; rw [coeff_evenPart,coeff_sqSub_even]
@[simp] theorem oddPart_sqSub (f : RPoly) : oddPart (sqSub f) = 0 := by
  ext i; rw [coeff_oddPart,coeff_sqSub_odd,coeff_zero]
@[simp] theorem evenPart_X_sqSub (f : RPoly) : evenPart (X * sqSub f) = 0 := by
  ext i; rw [coeff_evenPart, coeff_X_sqSub_even,coeff_zero]
@[simp] theorem oddPart_X_sqSub (f : RPoly) : oddPart (X * sqSub f) = f := by
  ext i; rw [coeff_oddPart,coeff_X_mul,coeff_sqSub_even]

theorem oddPart_sum {α : Type} (s : Finset α) (p : α → RPoly) :
    oddPart (∑ i ∈ s, p i) = ∑ i ∈ s, oddPart (p i) := by
  ext i; simp

theorem parts_mul (f g : RPoly) :
    f * g = sqSub (evenPart f * evenPart g + X * (oddPart f * oddPart g)) +
      X * sqSub (evenPart f * oddPart g + oddPart f * evenPart g) := by
  conv_lhs => rw [parts_eq f,parts_eq g]
  simp only [sqSub_add, sqSub_mul, sqSub_X]
  ring

theorem evenPart_mul (f g : RPoly) :
    evenPart (f*g) = evenPart f * evenPart g + X * (oddPart f * oddPart g) := by
  rw [parts_mul,evenPart_add,evenPart_sqSub,evenPart_X_sqSub,add_zero]

theorem oddPart_mul (f g : RPoly) :
    oddPart (f*g) = evenPart f * oddPart g + oddPart f * evenPart g := by
  rw [parts_mul,oddPart_add,oddPart_sqSub,oddPart_X_sqSub,zero_add]

@[simp] theorem negArg_sqSub (f : RPoly) : negArg (sqSub f) = sqSub f := by
  simp [negArg,sqSub,comp_assoc,pow_comp]

theorem negArg_parts (f : RPoly) : negArg f = sqSub (evenPart f) - X * sqSub (oddPart f) := by
  conv_lhs => rw [parts_eq f]
  simp [sqSub,negArg,comp_assoc,pow_comp,sub_eq_add_neg]

@[simp] theorem negArg_mul (f g : RPoly) : negArg (f*g) = negArg f * negArg g :=
  mul_comp _ _ _
@[simp] theorem negArg_negArg (f : RPoly) : negArg (negArg f) = f := comp_neg_X_comp_neg_X _
@[simp] theorem negArg_degree (f : RPoly) : (negArg f).natDegree = f.natDegree := by
  simp [negArg,natDegree_comp]

end CriticalFeedback
