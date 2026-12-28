module

public import Solution.RealDouble
public import Solution.NoNil
public import Solution.PencilRank

/-! # Real planes and maps in the two complex summands -/

public section
noncomputable section
open Matrix Module Complex
open scoped ComplexConjugate
namespace CriticalFeedback.Pencil
variable {ι κ σ : Type}

theorem conjugate_inside (U : RealPlane ι) (b : Bool) (x : Space ι)
    (h : x ∈ inside (doubled U) b) : conj ∘ x ∈ inside (doubled U) (!b) := by
  change put b x ∈ doubled U at h
  obtain ⟨a,ha,c,hc,he⟩ := h
  let s (z : Space (Twin ι)) := Sum.elim (conj ∘ pick true z) (conj ∘ pick false z)
  have hs : s (dup a c) = dup a (-c) := by
    funext i
    cases i <;> simp [s,pick,dup,sub_eq_add_neg]
  have hx : s (put b x) = put (!b) (conj ∘ x) := by
    funext i
    cases b <;> cases i <;> simp [s,pick,put]
  exact ⟨a,ha,-c,U.neg_mem hc,hs.symm.trans ((congrArg s he).trans hx)⟩

theorem doubled_balanced (U : RealPlane ι) : Balanced (doubled U) := by
  let f (b : Bool) : inside (doubled U) b →ₗ[ℝ] inside (doubled U) (!b) :=
    { toFun := fun x => ⟨conj ∘ x.val,conjugate_inside _ _ _ x.property⟩
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro c x; ext i; simp [Complex.real_smul] }
  let e : inside (doubled U) true ≃ₗ[ℝ] inside (doubled U) false :=
    LinearEquiv.ofLinearMap (f true) (f false)
      (by ext x i; simp [f]) (by ext x i; simp [f])
  have he := e.finrank_eq
  rw [real_dim,real_dim] at he
  unfold Balanced
  omega

variable [Fintype ι]

@[expose] def dupEquiv : (Space ι × Space ι) ≃ₗ[ℝ] Space (Twin ι) :=
  LinearEquiv.ofBijective dupLin ⟨dupLin_inj,dupLin_surj⟩

@[expose] def extensionReal (M : RealMap ι ι) : RealMap (Twin ι) (Twin ι) :=
  dupEquiv.conj (M.prodMap M)

theorem extensionReal_dup (M : RealMap ι ι) (x y : Space ι) :
    extensionReal M (dup x y) = dup (M x) (M y) := by
  change (dupEquiv.conj (M.prodMap M)) (dupEquiv (x,y)) = _
  simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rfl

@[expose] def extension (M : RealMap ι ι) : L (Twin ι) (Twin ι) where
  toFun := extensionReal M
  map_add' := map_add _
  map_smul' := by
    intro a z
    obtain ⟨x,y,rfl⟩ := dup_surj z
    rw [dup_smul,extensionReal_dup,extensionReal_dup,map_sub,map_add,map_smul,map_smul,
      map_smul,map_smul]
    exact (dup_smul _ _ _).symm

theorem extension_dup (M : RealMap ι ι) (x y : Space ι) :
    extension M (dup x y) = dup (M x) (M y) := extensionReal_dup _ _ _

theorem extension_nilpotent {M : RealMap ι ι} (hm : IsNilpotent M) :
    IsNilpotent (extension M) := by
  obtain ⟨n,hn⟩ := hm
  have hp (k : ℕ) (x y : Space ι) :
      (extension M ^ k) (dup x y) = dup ((M ^ k) x) ((M ^ k) y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,extension_dup]
      rfl
  refine ⟨n,LinearMap.ext fun z => ?_⟩
  obtain ⟨x,y,rfl⟩ := dup_surj z
  rw [hp,hn,LinearMap.zero_apply,LinearMap.zero_apply,dup_zero]
  rfl

variable [DecidableEq ι]

theorem paired_dup (P : Matrix κ ι ℂ) (x y : Space ι) :
    paired P (dup x y) = dup (P.toLin' x) (P.toLin' y) := by
  apply components
  · rw [paired,pick_left]
    change P.toLin' (x + I • y) = P.toLin' x + I • P.toLin' y
    rw [map_add,map_smul]
  · rw [paired,pick_right]
    change (P.map conj).toLin' (conj ∘ (x - I • y)) = conj ∘ (P.toLin' x - I • P.toLin' y)
    rw [← map_smul,← map_sub]
    exact funext fun i => ((starRingEnd ℂ).map_mulVec P (x - I • y) i).symm

theorem maps_doubled {P : Matrix κ ι ℂ} {U : RealPlane ι} {V : RealPlane κ}
    (h : Set.MapsTo P.toLin' U V) : Set.MapsTo (paired P) (doubled U) (doubled V) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨_,h hx,_,h hy,(paired_dup _ _ _).symm⟩

theorem NilTest.doubled_test [Fintype σ] [DecidableEq σ] {P Q : Matrix κ ι ℂ}
    {R : Matrix κ σ ℂ} {Y : RealPlane σ}
    (h : NilTest (P.toLin'.restrictScalars ℝ) (Q.toLin'.restrictScalars ℝ)
      (R.toLin'.restrictScalars ℝ) Y) :
    NilTest (paired P) (paired Q) (paired R) (doubled Y) := by
  obtain ⟨M,hn,hm,hi⟩ := h
  refine ⟨_,extension_nilpotent hn,?_,?_⟩
  · intro z
    obtain ⟨x,y,rfl⟩ := dup_surj z
    obtain ⟨a,ha,hx⟩ := hm x
    obtain ⟨b,hb,hy⟩ := hm y
    simp only [LinearMap.restrictScalars_apply] at hx hy
    exact ⟨dup a b,⟨a,ha,b,hb,rfl⟩,by
      rw [extension_dup,paired_dup,paired_dup,paired_dup,hx,hy,dup_add]⟩
  · rintro z _ ⟨a,ha,b,hb,rfl⟩ he
    obtain ⟨x,y,rfl⟩ := dup_surj z
    rw [paired_dup,paired_dup,← dup_add,← dup_zero] at he
    rw [hi x a ha (dup_inj he).1,hi y b hb (dup_inj he).2,dup_zero]

end CriticalFeedback.Pencil

