module

public import Solution.FirstMoments
public import Solution.MomentSeparation

/-! # Integration and leading degrees in the finite equation -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

@[simp] theorem negArg_add (f g : RPoly) : negArg (f+g) = negArg f + negArg g := add_comp ..
@[simp] theorem negArg_sub (f g : RPoly) : negArg (f-g) = negArg f - negArg g := sub_comp ..
@[simp] theorem negArg_neg (f : RPoly) : negArg (-f) = -negArg f := neg_comp ..
@[simp] theorem negArg_C (c : ℝ) : negArg (C c) = C c := C_comp ..
@[simp] theorem negArg_X : negArg X = -X := X_comp
@[simp] theorem negArg_hat (i : ℕ) : negArg (hat i) = hat i := by rw [hat_sq,negArg_sqSub]
@[simp] theorem negArg_zero : negArg 0 = 0 := zero_comp
@[simp] theorem negArg_eq_zero {f : RPoly} : negArg f = 0 ↔ f = 0 :=
  ⟨fun h => by rw [← negArg_negArg f,h,negArg_zero],by rintro rfl;exact negArg_zero⟩

theorem FiniteData.ok.u_ne (hl : l.ok a e) : l.u ≠ 0 := of_norm_one hl.2.1
theorem FiniteData.ok.w_ne (hl : l.ok a e) : l.core.w ≠ 0 := of_norm_one hl.1.2.2.2.2.2.2
theorem FiniteData.ok.G_ne (hl : l.ok a e) : l.G ≠ 0 :=
  mul_ne_zero hl.u_ne (mt negArg_eq_zero.mp hl.u_ne)
theorem FiniteData.ok.G_degree (hl : l.ok a e) : l.G.natDegree = 2*l.u.natDegree := by
  rw [G,natDegree_mul hl.u_ne (mt negArg_eq_zero.mp hl.u_ne),negArg_degree,two_mul]

theorem FiniteData.ok.scalar (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a) :
    meetSq (l.u*l.core.w) = meet (l.η * negArg l.core.w * l.D a) := by
  have h := hg.pR ha
  have hw := hl.1.w_bound
  unfold Grades.R at h
  have hz : meet (negArg l.core.w*l.Y a) = 0 :=
    (meet_first_zero ha hg hl.1).1 _ (by rw [negArg_degree];omega)
  rw [meetSq,negArg_mul,show l.u*l.core.w*(negArg l.u*negArg l.core.w) =
    l.G*l.core.w*negArg l.core.w by unfold G;ring,hl.2.2.2,add_mul,
    show C l.β' * l.Y a * negArg l.core.w = C l.β'*(negArg l.core.w*l.Y a) by ring,
    meet_add,meet_scale,hz,mul_zero,zero_add,mul_right_comm]

theorem degreeErrors : DegreeErrors := by
  intro a e l ha hg hl
  have hp := meetSq_pos (mul_ne_zero hl.u_ne hl.w_ne)
  have he := hl.scalar ha hg
  have hpos := hp.trans_eq he
  have hn : l.η ≠ 0 := by
    intro hz
    rw [hz,zero_mul,zero_mul,meet_zero] at hpos
    exact lt_irrefl _ hpos
  have hd : e.p₀ a-2 ≤ l.η.natDegree+l.core.w.natDegree := by
    by_contra! h
    exact hpos.ne' ((meet_first_zero ha hg hl.1).2 _ (natDegree_mul_le.trans_lt (by
      rw [negArg_degree];exact h)))
  have hm : l.D a ≠ 0 := (hl.1.DY_ne ha hg (by norm_num : (-1 : ℝ) ≠ 0)).1
  obtain ⟨hb,_,hk⟩ := hl.1.degrees ha hg (by norm_num : (-1 : ℝ) ≠ 0)
  change e.p₀ a ≤ (l.Y a).natDegree at hb
  change (l.D a).natDegree = (l.Y a).natDegree+1 at hk
  have hbig : (C l.β'*l.Y a).natDegree < (l.η*l.D a).natDegree := by
    rw [natDegree_mul hn hm,hk]
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)
  have h := congrArg natDegree hl.2.2.2
  rw [natDegree_mul hl.G_ne hl.w_ne,hl.G_degree,natDegree_add_eq_right_of_natDegree_lt hbig,
    natDegree_mul hn hm,hk] at h
  have hu := hl.2.2.1
  have hw := hl.1.w_bound
  have hr := hg.pR ha
  refine ⟨hp,he,hn,?_⟩
  unfold FiniteData.δ FiniteData.errU FiniteData.errW
  constructor <;> omega

end CriticalFeedback.Reflection
