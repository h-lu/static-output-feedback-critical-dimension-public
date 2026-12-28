module

public import Solution.GenericPlants
public import Solution.Arithmetic

/-! From an open obstruction to a complex-base-free polynomial witness, §2. -/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback.Bridge
open Degree
variable {F : Type} [Field F] {m p n N : ℕ}

theorem plane_comp (V : Mat (Polynomial F) m N) (Y : Mat F N m) (f : Polynomial F) :
    planeDet (V.map (fun g => g.comp f)) Y = (planeDet V Y).comp f := by
  change _ = compRingHom f (planeDet V Y)
  have h : (Y.map C).map (compRingHom f) = Y.map C := Matrix.ext fun _ _ => C_comp
  rw [planeDet,planeDet,← det_map_ring,Matrix.map_mul,h]
  rfl

theorem comp_cancel (g : Polynomial F) : (g.comp (X-1)).comp (X+1) = g := by
  rw [comp_assoc,sub_comp,X_comp,one_comp,add_sub_cancel_right,comp_X]

theorem translated_free {W : Mat RPoly m N} (hb : BaseFree (complexRows W)) :
    BaseFree (complexRows (W.map (fun g => g.comp (X-1)))) := by
  have he : complexRows (W.map (fun g => g.comp (X-1))) =
      (complexRows W).map (fun g => g.comp (X-1)) := by
    ext i j : 2
    simp [complexRows, map_comp]
  rw [he]
  intro Y hy hz
  rw [plane_comp] at hz
  apply hb Y hy
  rw [← comp_cancel (planeDet _ _),hz,zero_comp]

theorem translated_degree {W : Mat RPoly m N} (h : minorsLE n W) :
    minorsLE n (W.map (fun g => g.comp (X-1))) := by
  intro I
  change (minor (W.map (compRingHom (X-1))) I).natDegree ≤ _
  rw [minor_map]
  change ((minor W I).comp (X-1)).natDegree ≤ _
  rw [natDegree_comp, show (X-1 : RPoly).natDegree = 1 by simpa using natDegree_X_sub_C (1 : ℝ),mul_one]
  exact h I

theorem translated_witness (hm : 0 < m) (hp : 0 < p) {S : Plant m p}
    (hs : S ∈ good m p) (hn : S ∉ stabilizable m p hm hp)
    {W : Mat RPoly m (m+p)} (hw : companionOf S W) (hd : Admissible W)
    (hb : BaseFree (complexRows W)) : Witness (W.map (fun g => g.comp (X-1))) := by
  have hb' := translated_free hb
  refine ⟨((complexSections m p hm hp).2 _ (translated_degree hd.2.1) hb').1,hb',?_⟩
  intro Y hy c he
  rw [plane_comp] at he
  have he' := congrArg (fun g : RPoly => g.comp (X+1)) he
  rw [comp_cancel,mul_comp,C_comp,pow_comp,X_comp] at he'
  obtain ⟨_,_,_,_,h⟩ := hw
  have hf := (h Y hy).trans he'
  have hc := (extended_degree S Y).2
  rw [hf,coeff_C_mul,show ((X+1 : RPoly)^(m*p)).coeff (m*p) = 1 by
    have ht : (X+1 : RPoly).Monic := by simpa using monic_X_add_C (1 : ℝ)
    simpa [natDegree_pow] using (ht.pow (m*p)).coeff_natDegree, mul_one] at hc
  rw [hc] at hf
  exact hn ⟨_,stable_of_charpoly _ (exact_of_good hs hy hf).2⟩

theorem negativePolynomial : NegativePolynomial := by
  intro m p hm hp U hu ho hdis
  obtain ⟨_,hd,hw⟩ := genericPlants m p hm hp
  obtain ⟨S,hs,hu'⟩ := hd.exists_mem_open ho hu
  obtain ⟨W,hc,ha,hb⟩ := hw S hs
  exact ⟨S,W,hu',hc,hb,ha,translated_witness hm hp hs.1
    (Set.disjoint_left.mp hdis hu') hc ha hb⟩

theorem witness_of_margin (hm : 0 < m) (hp : 0 < p) (h : Margin m p hm hp) :
    ∃ V : Mat RPoly m (m+p), Witness V := by
  obtain ⟨U,hu,ho,he⟩ := h 1 one_pos
  have hd : Disjoint U (stabilizable m p hm hp) := by
    rw [Set.disjoint_left]
    rintro S hs ⟨K,hK⟩
    exact (zero_lt_one.trans (he S hs K)).asymm hK
  obtain ⟨_,W,_,_,_,_,hW⟩ := negativePolynomial m p hm hp U hu ho hd
  exact ⟨_,hW⟩

end CriticalFeedback.Bridge
