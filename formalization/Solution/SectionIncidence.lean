module

public import Solution.ChartJacobian

/-!
# General sections are simple

In the cell indexed by J, solve each incidence equation for its J coefficient.
There are weight J point coordinates and all the other coefficients are free.
This parametrizes the entire incidence over the cell. On the top cell the
singular part is cut out by a nonzero Jacobian polynomial.
-/

public section
noncomputable section
open Matrix Finset
open scoped Classical

namespace CriticalFeedback.Degree

variable {m N k : ℕ}

abbrev FormIndex (m N k : ℕ) := Fin k × Pivot m N
abbrev FormCoord (H : Forms ℂ m N k) : FormIndex m N k → ℂ := fun ij => H ij.1 ij.2
abbrev SecIndex (J : Pivot m N) (k : ℕ) :=
  Free J J ⊕ Fin k × {L : Pivot m N // L ≠ J}

theorem card_secIndex (J : Pivot m N) (k : ℕ) :
    Fintype.card (SecIndex J k) + k = weight J + Fintype.card (FormIndex m N k) := by
  have hc : Fintype.card {L : Pivot m N // L ≠ J} + 1 = Fintype.card (Pivot m N) := by
    have h := Fintype.card_subtype_compl (fun L => L = J)
    have hp : 0 < Fintype.card (Pivot m N) := Fintype.card_pos_iff.mpr ⟨J⟩
    rw [h]
    simp
    omega
  rw [Fintype.card_sum, card_free (adjacent_self J), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, hc]

@[expose] def secPoint (J : Pivot m N) (k : ℕ) (z : SecIndex J k → ℂ) (u : Free J J) :=
  z (.inl u)

@[expose] def secEntry (J : Pivot m N) (z : SecIndex J k → ℂ) (i : Fin k) (L : Pivot m N) :=
  if h : L ≠ J then z (.inr (i,⟨L,h⟩)) else 0

@[expose] def secForms (J : Pivot m N) (k : ℕ) (z : SecIndex J k → ℂ) : Forms ℂ m N k :=
  fun i L => if L = J then
    -∑ T ∈ univ.erase J, secEntry J z i T * plucker (chart J J (secPoint J k z)) T
  else secEntry J z i L

theorem poly_secPoint (J : Pivot m N) (k : ℕ) (u : Free J J) :
    IsPoly (fun z => secPoint J k z u) := IsPoly.coord _

theorem poly_secForms (J : Pivot m N) (k : ℕ) (i : Fin k) (L : Pivot m N) :
    IsPoly (fun z => secForms J k z i L) := by
  have h (T : Pivot m N) : IsPoly (fun z : SecIndex J k → ℂ => secEntry J z i T) := by
    unfold secEntry
    split
    · exact IsPoly.coord _
    · exact IsPoly.const _
  unfold secForms
  split
  · apply IsPoly.neg
    apply IsPoly.sum
    intro T
    exact (h T).mul ((poly_plucker _ _ _).comp (poly_secPoint _ _))
  · exact h L

theorem sec_lift (J : Pivot m N) (H : Forms ℂ m N k) (x : Free J J → ℂ)
    (h : chartEq J J H x = 0) :
    ∃ z, secPoint J k z = x ∧ secForms J k z = H := by
  let z : SecIndex J k → ℂ := Sum.elim x (fun v => H v.1 v.2.val)
  have hentry (i : Fin k) (L : Pivot m N) (hl : L ≠ J) : secEntry J z i L = H i L := by
    simp [secEntry, hl,z]
  refine ⟨z,rfl,?_⟩
  funext i L
  unfold secForms
  by_cases hl : L = J
  · subst L
    simp only [↓reduceIte]
    have he := congrFun h i
    change ∑ T, H i T * plucker (chart J J x) T = 0 at he
    rw [← add_sum_erase _ _ (mem_univ J), show plucker (chart J J x) J = 1 by
      rw [plucker, chart_rows, det_one], mul_one] at he
    rw [eq_neg_of_add_eq_zero_left he]
    congr 1
    exact sum_congr rfl (fun T hT => congrArg (· * _) (hentry i T (mem_erase.mp hT).1))
  · simpa only [hl, ↓reduceIte] using hentry i L hl

theorem General.mono {P Q : Forms ℂ m N k → Prop} (h : General P)
    (hp : ∀ H, P H → Q H) : General Q := by
  obtain ⟨D,hD,he⟩ := h
  exact ⟨D,hD,fun H hh => hp H (he H hh)⟩

theorem General.and {P Q : Forms ℂ m N k → Prop} (h : General P) (hq : General Q) :
    General (fun H => P H ∧ Q H) := by
  obtain ⟨A,ha,he⟩ := h
  obtain ⟨B,hb,hf⟩ := hq
  refine ⟨A*B,mul_ne_zero ha hb,fun H hh => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hh
  exact ⟨he H hh.1, hf H hh.2⟩

theorem general_all {α : Type} [Fintype α] {P : α → Forms ℂ m N k → Prop}
    (h : ∀ a, General (P a)) : General (fun H => ∀ a, P a H) := by
  choose D hn he using h
  refine ⟨∏ a, D a, prod_ne_zero_iff.mpr (fun a _ => hn a), fun H hh a => he a H ?_⟩
  rw [map_prod, prod_ne_zero_iff] at hh
  exact hh _ (mem_univ _)

/-- The differential is the actual Fréchet differential in the frozen
definition. When the cell has smaller weight there are no roots. -/
theorem general_chart (J : Pivot m N) (hk : weight J ≤ k) :
    General (fun H : Forms ℂ m N k => ∀ x, chartEq J J H x = 0 →
      weight J = k ∧ Function.Bijective (fderiv ℂ (chartEq J J H) x)) := by
  let F := fun z => FormCoord (secForms J k z)
  have hF : ∀ u, IsPoly (fun z => F z u) := fun u => poly_secForms J k u.1 u.2
  have hc := card_secIndex J k
  rcases hk.eq_or_lt with h|h
  · let e := Fintype.equivOfCardEq ((card_free (adjacent_self J)).trans
      (h.trans (Fintype.card_fin k).symm))
    let g := fun z => jacobian J J e (secForms J k z) (secPoint J k z)
    have hg : IsPoly g := poly_jacobian J J e (poly_secForms _ _) (poly_secPoint _ _)
    have hn : ∃ z, g z ≠ 0 := by
      obtain ⟨H,h0,hn⟩ := regular_origin J J e
      obtain ⟨z,hz,he⟩ := sec_lift _ _ _ h0
      exact ⟨z, by unfold g; rw [hz, he]; exact hn⟩
    obtain ⟨p,hp,he⟩ := IsPoly.hypersurface hF hg hn (by omega)
    refine ⟨p,hp,fun H hH x hx => ⟨h,(jacobian_iff _ _ e _ _).mp ?_⟩⟩
    obtain ⟨z,hz,hf⟩ := sec_lift _ _ _ hx
    intro ha
    have he' := he z (by unfold g; rw [hz,hf]; exact ha)
    unfold F at he'
    rw [hf] at he'
    exact hH he'
  · obtain ⟨p,hp,he⟩ := IsPoly.lower hF (by omega)
    refine ⟨p,hp,fun H hH x hx => False.elim (hH ?_)⟩
    obtain ⟨z,-,hf⟩ := sec_lift _ _ _ hx
    exact (show MvPolynomial.eval (FormCoord H) p = 0 by rw [← hf]; exact he z)

theorem general_simple (I : Pivot m N) (hk : weight I = k) :
    General (fun H : Forms ℂ m N k => simpleSection I H) := by
  have h := general_all (fun J : {J // Below J I} =>
    general_chart J.val (J.property.weight_le.trans hk.le))
  apply h.mono
  rintro H hH W ⟨Y,hy,he,hz⟩
  obtain ⟨J,hj,-⟩ := pivots_exists_unique hy.1
  obtain ⟨x,hx⟩ := chart_of_pivots hj
  have hb := hy.2 J hj.1
  have hu := (equations_equiv H hy.1 hx).mpr hz
  obtain ⟨hw,hd⟩ := hH ⟨J,hb⟩ x hu
  have hji : J = I := hb.eq_of_weight_le (hk.trans hw.symm).le
  subst J
  exact ⟨x,hx.trans he,hu,hd⟩

end CriticalFeedback.Degree
