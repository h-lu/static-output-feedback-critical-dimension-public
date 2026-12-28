module

public import Solution.GraphEdge

/-! # The signed twisted Hankel block of the limiting frame -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation

theorem Size.room (d : Size) : d.m ≤ d.N := Nat.le_add_right _ _

@[expose] def sg (i : ℕ) := algebraMap ℝ RF (sign i)

theorem sign_mul (i j : ℕ) : sign (i+j) = sign i * sign j := pow_add _ _ _
theorem sign_sq (i : ℕ) : sign i * sign i = 1 := by
  rw [sign,← mul_pow,neg_mul_neg,one_mul,one_pow]
theorem sg_mul (i j : ℕ) : sg (i+j) = sg i * sg j := by rw [sg,sign_mul,map_mul];rfl
theorem sg_sq (i : ℕ) : sg i * sg i = 1 := by rw [sg,← map_mul,sign_sq,map_one]
theorem sg_ne (i : ℕ) : sg i ≠ 0 := left_ne_zero_of_mul ((sg_sq i).trans_ne one_ne_zero)

variable {d : Size} {q c : ℝ} {Y : StackMat d} {i r : ℕ}

@[expose] def graphCoeff (d : Size) (i : ℕ) (Y : StackMat d) (n : ℕ) :=
  sg i * edge d.room i Y n

theorem active_corner (hq : q ≠ 0) (h : PrefixFrame d.room q c i Y)
    (hend : ∀ j ≥ r, edge d.room i Y j = 0) (x : Fin d.N) (j : Fin d.m)
    (hx : i ≤ x.val) (hj : i ≤ j.val) :
    Y (slot true x) j =
      sg i * anti r (graphCoeff d i Y) q c (x.val-i) (d.m-1-j.val) := by
  have ht := h.corner hq (x.val-i) (by omega) j hj
  rw [show (⟨i+(x.val-i),by omega⟩ : Fin d.N) = x from Fin.ext (by dsimp;omega)] at ht
  rw [ht,anti]
  split_ifs with hz
  · rw [graphCoeff,twist_eq hq,map_mul,
      show twisted hq c (x.val-i) (sg i) = sg i from by
        rw [← twist_eq,sg,twist_real hq],
      ← mul_assoc,sg_sq,one_mul]
  rw [hend _ (by omega),twist_eq hq,map_zero,mul_zero]

theorem frame_as_graph (hq : q ≠ 0) (h : PrefixFrame d.room q c i Y)
    (hend : ∀ j ≥ r, edge d.room i Y j = 0) (a : RPoly) (ξ : ℝ) :
    Y = graphFrame d ⟨i,d.m-i-r,r⟩ q c ⟨a,graphCoeff d i Y,ξ⟩ := by
  apply Matrix.ext
  intro x j
  obtain ⟨b,x,rfl⟩ := slot_surj x
  cases b
  · rw [h.bot]
    simp [graphFrame,slot_val]
  simp only [graphFrame,of_apply,slot_val,ite_true,ite_eq_left x.isLt]
  rcases lt_or_ge x.val i with hx|hx
  · rw [h.top x j hx]
    split_ifs <;> first | rfl | omega
  rcases lt_or_ge j.val i with hj|hj
  · rw [h.pure _ _ hj hx,ite_eq_left hj,ite_eq_right (by omega)]
  rw [active_corner hq h hend x j hx hj,ite_eq_right (not_lt.mpr hj)]
  split_ifs with hc
  · rfl
  rw [anti,ite_eq_right (by omega),mul_zero]

theorem graph_basis (hq : q ≠ 0) (hy : Frame Y) (hs : shiftInto q c Y)
    {ω : Blade (d.N+d.N) d.m} (hw : represents ω 1 Y) :
    ∃ (l : Block) (a : RPoly) (b : ℕ → RF), l.ok d ∧ a ≠ 0 ∧
      (0 < l.r → b (l.r-1) ≠ 0) ∧ ∀ ξ : ℝ,
      represents ω a (graphFrame d l q c ⟨a,b,ξ⟩) ∧
      spanCols Y = spanCols (graphFrame d l q c ⟨a,b,ξ⟩) := by
  obtain ⟨i,Z,a,h,ha,hw',hz⟩ := prefix_exists d.room hq hy hs hw
  obtain ⟨r,hr,hn,hend⟩ := finite_height _ (edge_end d.room i Z)
  refine ⟨⟨i,d.m-i-r,r⟩,a,graphCoeff d i Z,?_,ha,fun hpos => mul_ne_zero (sg_ne _) (hn hpos),
    fun ξ => ?_⟩
  · have := h.size
    unfold Block.ok
    dsimp
    omega
  rw [← frame_as_graph hq h hend]
  exact ⟨hw',hz⟩

end CriticalFeedback.Dilation
