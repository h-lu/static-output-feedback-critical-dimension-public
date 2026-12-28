module

public import Solution.TriangularBasis

/-! # The missing coefficient as a fixed linear combination -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

@[expose] def expansionSpace (a : ℕ) (e : Grades) : Submodule ℝ (RPoly × RPoly) where
  carrier := {x | TExpansion a e x.1 x.2}
  zero_mem' := TExpansion.zero a e
  add_mem' {x y} := fun h k => TExpansion.add h k
  smul_mem' t x h := by
    change TExpansion a e (t • x.1) (t • x.2)
    simpa only [← smul_eq_C_mul] using TExpansion.scale h t

theorem TExpansion.zero_left {Z : RPoly} (h : TExpansion a e 0 Z) : Z = 0 := by
  obtain ⟨c,hc,hy,hz⟩ := h
  let I := (range (e.M a)).filter (fun i => c i ≠ 0)
  by_cases hi : I.Nonempty
  · let j := I.max' hi
    obtain ⟨hm,hj⟩ := mem_filter.mp (I.max'_mem hi)
    have ht := congrArg (fun p : RPoly => p.coeff j) hy
    rw [coeff_zero,finsetSum_coeff,sum_eq_single_of_mem j hm,coeff_C_mul,T_top,mul_one] at ht
    · exact (hj ht.symm).elim
    intro i hi' hne
    rw [coeff_C_mul]
    by_cases hn : c i = 0
    · rw [hn,zero_mul]
    have hl : i ≤ j := le_max' I _ (mem_filter.mpr ⟨hi',hn⟩)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [T_degree];omega),mul_zero]
  rw [hz]
  apply sum_eq_zero
  intro i hm
  rw [show c i = 0 from by_contra fun hn => hi ⟨i,mem_filter.mpr ⟨hm,hn⟩⟩,map_zero,zero_mul]

theorem TExpansion.missing {Y Z : RPoly} (h : TExpansion a e Y Z) (ha : 1 ≤ a)
    (hg : e.ok a) (he : Even e.ℓ)
    (h0 : ∀ i < e.gap-1, (reflect (e.M a) (C (μ a)*X*Y-Z)).coeff i = 0) :
    (reflect (e.M a) (C (μ a)*X*Y-Z)).coeff (e.gap-1) = 0 := by
  by_cases hn : Y = 0
  · subst Y
    rw [h.zero_left,mul_zero,sub_zero,reflect_zero,coeff_zero]
  obtain ⟨hy,ht,hz,c,hc,hk,_⟩ := h.top hn
  have hd : (C (μ a)*X*Y-Z).natDegree = Y.natDegree+1 := by
    have hb : (C (μ a)*X*Y).natDegree = Y.natDegree+1 := by
      rw [mul_assoc,natDegree_C_mul (mu_pos _).ne',natDegree_X_mul hn]
    exact (natDegree_sub_eq_left_of_natDegree_lt (hz.trans_lt (by omega))).trans hb
  have hb := hg.basis_bounds ha
  have hp := hg.p_even ha he
  have hu : Y.natDegree ≤ e.p₀ a+1 := by
    by_contra! hh
    have hx := h0 (e.M a-(Y.natDegree+1)) (by omega)
    rw [coeff_reflect,revAt_le (by omega),show e.M a-(e.M a-(Y.natDegree+1)) =
        Y.natDegree+1 by omega,← hd,coeff_natDegree,leadingCoeff_eq_zero] at hx
    rw [hx,natDegree_zero] at hd
    omega
  have hi := (hc _ (hk.trans_ne (leadingCoeff_ne_zero.mpr hn))).1
  rw [firstIndex,ite_eq_left he] at hi
  have hu' : Y.natDegree ≤ e.p₀ a := by
    simp only [Nat.even_iff] at hi
    split at hi <;> omega
  rw [coeff_reflect,revAt_le (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

@[expose] def atIndex (a : ℕ) (e : Grades) (i : ℕ) : expansionSpace a e →ₗ[ℝ] ℝ where
  toFun x := (reflect (e.M a) (C (μ a)*X*x.val.1-x.val.2)).coeff i
  map_add' x y := by
    simp only [Submodule.coe_add,Prod.fst_add,Prod.snd_add,mul_add,add_sub_add_comm,
      reflect_add,coeff_add]
  map_smul' t x := by
    simp only [Submodule.coe_smul_of_tower,Prod.smul_fst,Prod.smul_snd,smul_eq_C_mul]
    rw [mul_left_comm,← mul_sub,reflect_C_mul,coeff_C_mul];rfl

theorem missing_weights (ha : 1 ≤ a) (hg : e.ok a) (he : Even e.ℓ) :
    ∃ w : Fin (e.gap-1) → ℝ, ∀ x : Core, x.ok e →
      let D := x.barD e a (-1)
      D.coeff (e.gap-1) = ∑ i, w i*D.coeff i.val := by
  let f (i : Fin (e.gap-1)) := atIndex a e i.val
  have h : ⨅ i, LinearMap.ker (f i) ≤ LinearMap.ker (atIndex a e (e.gap-1)) := by
    intro x hx
    exact TExpansion.missing x.property ha hg he (fun i hi =>
      ((Submodule.mem_iInf _).mp hx ⟨i,hi⟩ : x ∈ LinearMap.ker (f ⟨i,hi⟩)))
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (mem_span_of_iInf_ker_le_ker h)
  refine ⟨w,fun x hx => ?_⟩
  let z : expansionSpace a e :=
    ⟨(x.Y a (-1),C (μ a)*X*x.Y a (-1)-x.D a (-1)),core_expansion ha hg hx (-1)⟩
  have hk := DFunLike.congr_fun hw.symm z
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,atIndex,
    LinearMap.coe_mk,AddHom.coe_mk,f,z,sub_sub_cancel,Core.barD] using hk

theorem triangular : Triangular := by
  intro a e ha hg he
  exact ⟨unitFactor_zero ha,(mu_pos _).ne',basis_first ha hg,fun x hx =>
    ⟨triangular_direct ha x,hx.triangular ha,hx.odd_basis ha hg he⟩,missing_weights ha hg he,
    fun _ hl hr => hl.hSharp_ne ha hg hr⟩

end CriticalFeedback.Reflection
