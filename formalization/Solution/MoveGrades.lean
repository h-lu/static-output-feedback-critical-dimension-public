module

public import Solution.CenterLists
public import Support.Symbols

/-! # The three arrangements of the moving lists -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size}

theorem parity_L (hd : d.valid) (hm : d.moving) : d.L%2+d.e = 1 := by
  rw [hd.L_eq,mul_assoc]
  rcases hm with ⟨he,_,_,ha⟩|⟨he,ha,_⟩|⟨he,ha,_⟩
  · rw [he,one_mul];omega
  all_goals rw [he,zero_mul];rw [Nat.odd_iff] at ha;omega

theorem ell_eq (hd : d.valid) (hm : d.moving) :
    2*ell d + 1 = d.L + d.e := by
  have := parity_L hd hm
  unfold ell
  omega

theorem lam_eq (hd : d.valid) (hm : d.moving) : lam d = d.e := by
  rw [lam,ell_eq hd hm,Nat.add_sub_cancel_left]

theorem ell_ge (hd : d.valid) : 2 ≤ ell d := by
  have := hd.2.1
  have := hd.2.2.2
  have hp : 3 ≤ d.p := by unfold Size.p;omega
  have := Nat.mul_le_mul hd.2.2.2 hp
  unfold ell Size.L Size.n
  omega

theorem layout_O (ho : d.typeO) : layout d = ⟨d.a,d.a,d.D,d.D⟩ := ite_eq_left ho.1

theorem layout_M (hm : d.typeM) : layout d = ⟨d.a,d.a-1,d.D,d.D-1⟩ := by
  simp [layout,hm.1,hm.2.2]

theorem layout_N (hn : d.typeN) : layout d = ⟨d.b,d.b,d.D-1,d.D⟩ := by
  simp [layout,hn.1,not_le.mpr hn.2.2]

theorem same_O (hd : d.valid) (ho : d.typeO) : layout d = Centered.layout d := by
  have hg : d.g = d.a := by have := hd.g_eq;have := ho.1;omega
  rw [layout_O ho,Centered.layout,hd.dG_eq,hg]
  rfl

theorem same_M (hm : d.typeM) : layout d = Centered.layout d := by
  simp [layout_M hm,Centered.layout,Size.dG,Size.g,hm.1]

theorem length_N (hn : d.typeN) : (layout d).n = d.p := by
  rw [layout_N hn,Lists.n,Size.p,two_mul]

theorem common_N (hd : d.valid) (hn : d.typeN) : (layout d).h = 2*d.a*d.b+d.b := by
  have := hd.1
  rw [layout_N hn,Lists.h]
  dsimp only [Size.D]
  rw [show d.a+d.b-1+1-d.b=d.a by omega,show d.a+d.b+1-d.b=d.a+1 by omega]
  ring

theorem valid (hd : d.valid) (hm : d.moving) : (layout d).valid := by
  rcases hm with ho|hm|hn
  · rw [same_O hd ho];exact Centered.valid hd
  · rw [same_M hm];exact Centered.valid hd
  rw [layout_N hn]
  exact ⟨hd.2.1,hd.2.1,by dsimp [Size.D];have := hd.1;omega,Nat.le_add_left _ _⟩

theorem grades (hd : d.valid) (hm : d.moving) :
    (layout d).jGrade = 2*ell d ∧ (layout d).wGrade = d.L := by
  have he := ell_eq hd hm
  have := hd.a_lt_L
  rcases hm with ho|hm|hn
  · rw [same_O hd ho,Centered.j_grade hd,Centered.w_grade hd,Centered.top]
    omega
  · rw [same_M hm,Centered.j_grade hd,Centered.w_grade hd,Centered.top]
    omega
  rw [Lists.jGrade,Lists.wGrade,common_N hd hn,layout_N hn]
  have h := hd.L_eq
  rw [hn.1,zero_mul] at h
  have ha := hd.1
  have hb := hd.2.1
  rw [hn.1] at he
  dsimp only [Size.D]
  constructor <;> omega

theorem P_translate (n : ℕ) (c : ℝ) :
    ((P n).comp (X+C c)).natDegree = n ∧ (P n).comp (X+C c) ≠ 0 := by
  have he : ((P n).comp (X+C c)).natDegree = n := by
    rw [natDegree_comp,natDegree_X_add_C,P_degree,mul_one]
  refine ⟨he,?_⟩
  cases n with
  | zero => simp [P]
  | succ n => intro h;rw [h,natDegree_zero] at he;omega

theorem targets (hd : d.valid) (hm : d.moving) (c : ℝ) :
    grade (layout d).jGrade (J d c) ∧ grade (layout d).wGrade (W d c) ∧
      J d c ≠ 0 ∧ W d c ≠ 0 := by
  have ht := ell_eq hd hm
  have := hd.2.2.1
  rw [(grades hd hm).1,(grades hd hm).2,grade_nat,grade_nat,J,W]
  split
  · exact ⟨(P_translate _ _).1.le.trans (by omega),(P_translate _ _).1.le.trans (by omega),
      (P_translate _ _).2,(P_translate _ _).2⟩
  rw [natDegree_neg]
  exact ⟨natDegree_reflect_le.trans (max_le (by omega) ((P_translate _ _).1.le.trans (by omega))),
    natDegree_reflect_le.trans (max_le le_rfl (P_translate _ _).1.le),
    mt reflect_eq_zero_iff.mp (P_translate _ _).2,neg_ne_zero.mpr (mt reflect_eq_zero_iff.mp
      (P_translate _ _).2)⟩

theorem choiceGrades : ChoiceGrades := by
  intro d hd hm
  exact ⟨valid hd hm,fun ho => ⟨by rw [layout_O ho];exact ho.2.1,
    by rw [same_O hd ho];exact Centered.length hd⟩,
    fun hm => by rw [same_M hm];exact Centered.length hd,length_N,lam_eq hd hm,ell_ge hd,
    (grades hd hm).1,(grades hd hm).2,targets hd hm⟩

end CriticalFeedback.Dilation.Move
