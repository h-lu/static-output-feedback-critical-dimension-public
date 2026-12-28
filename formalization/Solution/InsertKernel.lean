module

public import Solution.ShiftEvaluation

/-! # The shifted ranges in the kernel of the full limiting form -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n a k t : ℕ} {M : ℕ → Form n} {T : Form n} {Y Z : Vec n} {u y : ℕ → Vec n}
  {q : ℕ → ℝ} {L : Submodule RPoly (Vec n)}

@[expose] def insertKer (T : Form n) : Submodule RPoly (Vec n) where
  carrier := {Y | insertV T Y = 0}
  zero_mem' := zero_vecMul _
  add_mem' := fun {Y Z} (hy : insertV T Y = 0) (hz : insertV T Z = 0) => by
    change insertV T (Y+Z) = 0
    rw [show insertV T (Y+Z) = insertV T Y + insertV T Z from add_vecMul _ _ _,hy,hz,add_zero]
  smul_mem' := fun p Y (hy : insertV T Y = 0) => by
    change insertV T (scaleV p Y) = 0
    rw [insert_scale,hy,scaleV_zero_vec]

theorem insertKer_cancels (T : Form n) : cancels (insertKer T) := by
  intro p Y hp h
  change insertV T (scaleV p Y) = 0 at h
  rw [insert_scale] at h
  exact scaleV_cancel hp (h.trans (scaleV_zero_vec _).symm)

theorem insertKer_kills (h : below Y k ≤ insertKer T) : annihilates T Y k :=
  fun _ hj => h (below_mem _ hj)

theorem insert_range (h : mlim k M T)
    (he : ∀ i j, 1 ≤ j → j ≤ t → insertV (M i) (step (q i) (y i) j) = 0) :
    shiftRange a q y (insertKer T) 1 t := by
  intro p Z hp hz
  apply (h.insert hz).zero
  intro i
  exact action_insert fun j hj hn => he i j
    (Nat.one_le_iff_ne_zero.mpr fun e => hn (e ▸ (hp _).2 zero_lt_one)) (hj.trans (hp _).1)

theorem moduloLower.insert {b : ℕ} (h : moduloLower a L y Y) (hl : L ≤ insertKer T)
    (ht : mlim k M T) (hu : vlim b u Z) (he : ∀ i, insertV (M i) (y i) = u i) :
    insertV T Y = Z := by
  obtain ⟨V,hV,hv⟩ := h
  have hz : insertV T (V-Y) = 0 := hl hv
  rw [insert_sub,sub_eq_zero] at hz
  exact hz.symm.trans ((ht.insert hV).unique hu he)

theorem moduloLower.mem_insertKer (h : moduloLower a L y Y) (hl : L ≤ insertKer T)
    (ht : mlim k M T) (he : ∀ i, insertV (M i) (y i) = 0) : Y ∈ insertKer T := by
  obtain ⟨V,hV,hv⟩ := h
  have hz : insertV T (V-Y) = 0 := hl hv
  rw [insert_sub,sub_eq_zero] at hz
  exact hz.symm.trans ((ht.insert hV).zero he)

theorem half_mem {r : ℕ} (h : halfPower r Y ∈ insertKer T) : Y ∈ insertKer T :=
  insertKer_cancels T _ _ (mul_ne_zero (C_ne_zero.mpr (by norm_num : (1/2:ℝ) ≠ 0))
    (pow_ne_zero _ X_ne_zero)) h

variable {d : Size} {x : ℕ → Sample (layout d)} {v : Values (layout d)} {A : Form (layout d).n}

theorem Actual.insert_lower (h : Actual d false q x v) (hs : (layout d).valid)
    (ht : mlim (layout d).w₀ (fun i => sampleMW (layout d) (q i) (x i)) A) :
    let s := layout d
    (below v.rows.A (nA s) ⊔ below v.rows.B (nB s) ≤ insertKer A) ∧
    (below v.rows.C (nC s-1) ⊔ below v.rows.D (nD s-1) ≤ insertKer A) := by
  have hf := fun i => (deletionIdentity _ _ _ hs (h.valid i) (h.sample i)).2.2.2.2.2.2.2
  have hg := hs.2.1
  have ha := hs.1
  constructor
  · apply h.inputs.lowerF hs (insertKer_cancels _) (t := 1)
    apply insert_range ht
    intro i j hj hj'
    rw [sampleMW,insert_scaleM,(hf i).1 j hj (by omega),scaleV_zero_vec]
  apply h.inputs.lowerG hs (insertKer_cancels _) (t := 1) le_rfl
  apply insert_range ht
  intro i j hj hj'
  rw [sampleMW,insert_scaleM,(hf i).2 j hj (by omega),scaleV_zero_vec]

end CriticalFeedback.Dilation.Move
