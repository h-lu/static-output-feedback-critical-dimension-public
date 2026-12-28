module

public import Solution.TwoAngle

/-! # Exact count of the distinct roots of the odd part -/

public section
noncomputable section
open Polynomial Filter Topology Real

namespace CriticalFeedback.Two

variable {d : ℕ} {T : RPoly}

theorem Target.odd_ne (h : Target d T) (hd : 3 ≤ d) : oddPart T ≠ 0 := by
  obtain ⟨θ,ht,hz,hl,hθ⟩ := h.2.angle
  have hn : (1 : ℝ) < T.natDegree := by exact_mod_cast (show 1 < T.natDegree by
    rw [h.1]; omega)
  have hp := div_pos pi_pos (by norm_num : (0 : ℝ) < 2)
  obtain ⟨t,ht',he⟩ := angle_level ht hz hl hp (lt_mul_of_one_lt_left hp hn)
  obtain ⟨r,hr,_⟩ := hθ t
  intro ho
  have hh : axis T t = 0 := by
    apply Complex.ext
    · rw [hr,he,cos_pi_div_two,mul_zero,Complex.zero_re]
    · rw [axis_im,ho,eval_zero,mul_zero,Complex.zero_im]
  have hn' := (h.2 _ hh).1
  simp [ht'.ne'] at hn'

theorem Target.odd_roots (h : Target d T) (hd : 3 ≤ d) :
    ∃ x : Fin (d-2) → ℝ, Function.Injective x ∧ ∀ i, x i < 0 ∧ (oddPart T).IsRoot (x i) := by
  obtain ⟨θ,ht,hz,hl,hθ⟩ := h.2.angle
  have hθ' (i : Fin (d-2)) : ∃ t : ℝ, 0 < t ∧ θ t = ((i.val+1 : ℕ) : ℝ) * π := by
    apply angle_level ht hz hl (mul_pos (by positivity) pi_pos)
    have hm : (↑(i.val+1) : ℝ) * 2 < T.natDegree := by
      exact_mod_cast (show (i.val+1)*2 < T.natDegree by rw [h.1]; omega)
    nlinarith [mul_lt_mul_of_pos_right hm pi_pos]
  choose t hpos hang using hθ'
  refine ⟨fun i => -(t i ^ 2), ?_, ?_⟩
  · intro i j he
    have he' : t i = t j := by
      dsimp only at he
      nlinarith [hpos i,hpos j]
    have hc := mul_right_cancel₀ pi_pos.ne'
      ((hang i).symm.trans ((congrArg θ he').trans (hang j)))
    exact Fin.ext (Nat.succ.inj (Nat.cast_injective (R := ℝ) hc))
  · intro i
    obtain ⟨r,_,hr⟩ := hθ (t i)
    rw [axis_im,hang,sin_nat_mul_pi,mul_zero] at hr
    exact ⟨neg_neg_of_pos (pow_pos (hpos i) _), (mul_eq_zero.mp hr).resolve_left (hpos i).ne'⟩

theorem root_count {n : ℕ} {f : RPoly} {x : Fin n → ℝ} (hf : f ≠ 0)
    (hd : f.natDegree ≤ n) (hi : Function.Injective x)
    (hx : ∀ i, x i < 0 ∧ f.IsRoot (x i)) :
    f.natDegree = n ∧ NegativeRoots f ∧ f.roots.toFinset.card = n := by
  classical
  let s := Finset.univ.image x
  have hs : s.card = n := by unfold s; rw [Finset.card_image_of_injective _ hi,
      Finset.card_univ,Fintype.card_fin]
  have hle : s ⊆ f.roots.toFinset := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact Multiset.mem_toFinset.mpr ((mem_roots hf).mpr (hx i).2)
  have hsup := f.roots.toFinset_card_le.trans (card_roots' f)
  have hcard := Finset.card_le_card hle
  refine ⟨by omega, ?_, by omega⟩
  let p := f.map Complex.ofRealHom
  let y : Fin n → ℂ := Complex.ofRealHom ∘ x
  have hp : p ≠ 0 := Polynomial.map_ne_zero hf
  have hc : (Finset.univ.image y).card = n := by
    rw [Finset.card_image_of_injective _ (Complex.ofRealHom.injective.comp hi),
      Finset.card_univ, Fintype.card_fin]
  have he : Finset.univ.image y = p.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hp).mpr
      change (f.map Complex.ofRealHom).eval (Complex.ofRealHom (x i)) = 0
      rw [eval_map, eval₂_at_apply, show f.eval (x i) = 0 from (hx i).2, map_zero]
    · rw [hc]
      exact p.roots.toFinset_card_le.trans ((card_roots' p).trans (by
        rw [show p = f.map Complex.ofRealHom from rfl,natDegree_map]; exact hd))
  intro z hz
  have hmem : z ∈ p.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hp).mpr
    rw [IsRoot,show p = f.map Complex.ofRealHom from rfl,eval_map,hz]
  rw [← he] at hmem
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
  exact ⟨rfl,(hx i).1⟩

theorem oddRootDescent : OddRootDescent := by
  intro d hd T ht
  obtain ⟨x,hi,hx⟩ := ht.odd_roots hd
  apply root_count (ht.odd_ne hd) _ hi hx
  exact (oddPart_degree T).trans (by rw [ht.1]; omega)

theorem descent : Descent := by
  intro d k ℓ h f g T M hd ht ha he
  obtain ⟨c,hc⟩ := he
  have ho := congrArg oddPart hc
  rw [(evenFactorization ℓ h f g M).2.1,evenFactor_eq,← sqSub_mul,oddPart_sqSub,
    oddPart_C_mul] at ho
  have hz := C_eq_zero.mp ((mul_eq_zero.mp ho.symm).resolve_right (ht.odd_ne hd.1))
  rw [hz,C_0,zero_mul] at hc
  exact descend_zero ha hc

theorem doubledTest : DoubledTest := by
  intro d ℓ T M hd ht _ hm F G B D s h hs hne hb
  rcases hm with ⟨hodd,rfl⟩|⟨heven,_,_,hm⟩
  · have he := doubled_odd hodd h hs hne hb
    refine ⟨offLine_shorter he.2.1 (he.2.2.trans_lt ?_),fun _ => he⟩
    rw [(oddRootDescent d hd.1 T ht).1]
    have := hd.1
    omega
  · exact ⟨doubled_even hm h hs hne hb, fun ho => (Nat.not_even_iff_odd.mpr ho heven).elim⟩

end CriticalFeedback.Two
