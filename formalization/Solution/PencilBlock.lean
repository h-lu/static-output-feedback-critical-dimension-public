module

public import Solution.PencilIncidence

/-! # Dimension bound for the undoubled complex pencil -/

public section
noncomputable section
open Module
namespace CriticalFeedback.Pencil

variable {ι κ σ : Type}

theorem plane_le [Fintype ι] (U : Plane ι) : finrank ℂ U ≤ Fintype.card ι :=
  U.finrank_le.trans_eq (finrank_pi ℂ)

theorem motion_dim [Fintype ι] [Fintype κ] (U : Plane ι) (V : Plane κ) :
    finrank ℂ (Motion U V) = finrank ℂ U * (Fintype.card κ - finrank ℂ V) := by
  unfold Motion Space
  rw [finrank_linearMap,Submodule.finrank_quotient,finrank_pi]

@[expose] def FreeTriple (P Q : L ι κ) (R : L σ κ) : Prop :=
  ∀ (A B : L ι κ) (C : L σ κ), ∃ D : Diff,
    variation P D = A ∧ variation Q D = B ∧ variation R D = C

theorem FreeTriple.bound [Fintype ι] [Fintype κ] [Fintype σ] {P Q : L ι κ} {R : L σ κ}
    (h : FreeTriple P Q R) {U : Plane ι} {V : Plane κ} {Y : Plane σ}
    (hp : Set.MapsTo P U V) (hq : Set.MapsTo Q U V) (hr : Set.MapsTo R Y V) :
    let k := finrank ℂ U
    let v := finrank ℂ V
    let y := finrank ℂ Y
    (k+k+y)*(Fintype.card κ-v) ≤ k*(Fintype.card ι-k) + v*(Fintype.card κ-v) +
      y*(Fintype.card σ-y) := by
  have hh := incidence_bound U V Y ⊤ ⊤ ⊤ ⊤ ⊤ (by simp) (by simp) (by simp)
    P Q R hp hq hr (by
      intro a _ b _ c _
      obtain ⟨A,rfl⟩ := restrict_surj U V a
      obtain ⟨B,rfl⟩ := restrict_surj U V b
      obtain ⟨C,rfl⟩ := restrict_surj Y V c
      obtain ⟨D,hA,hB,hC⟩ := h A B C
      exact ⟨D,by rw [hA],by rw [hB],by rw [hC]⟩)
  simp only [finrank_top,motion_dim] at hh
  simpa only [add_mul] using hh

theorem block_arithmetic {a b n k v y : ℕ} (hn : n = 2*a*b) (hab : a ≤ b)
    (hk : k ≤ n) (hy : y ≤ 2*a) (hy' : y ≤ a+b)
    (h : (k+k+y)*(n+a-v) ≤ k*(n-k) + v*(n+a-v) + y*(a+b-y)) :
    k + min y a ≤ v := by
  have hc : y*(a+b-y) ≤ n := by
    rw [hn]
    by_cases ha : y ≤ a
    · exact (Nat.mul_le_mul ha (show a+b-y ≤ 2*b by omega)).trans_eq (by ring)
    · exact Nat.mul_le_mul hy (by omega)
  by_contra! hv
  have h2 : (k+1)*(n-k+1) ≤ (k+k+y-v)*(n+a-v) := Nat.mul_le_mul (by omega) (by omega)
  have he : (k+1)*(n-k+1) = k*(n-k)+n+1 := by
    rw [Nat.add_mul,one_mul,Nat.mul_add,mul_one]
    omega
  rw [he,Nat.sub_mul] at h2
  omega

theorem FreeTriple.growth [Fintype ι] [Fintype κ] [Fintype σ] {P Q : L ι κ} {R : L σ κ}
    (h : FreeTriple P Q R) {a b : ℕ} (hab : a ≤ b)
    (hn : Fintype.card ι = 2*a*b) (hk : Fintype.card κ = Fintype.card ι + a)
    (hs : Fintype.card σ = a + b)
    {U : Plane ι} {V : Plane κ} {Y : Plane σ} (hy : finrank ℂ Y ≤ 2*a)
    (hp : Set.MapsTo P U V) (hq : Set.MapsTo Q U V) (hr : Set.MapsTo R Y V) :
    finrank ℂ U + min (finrank ℂ Y) a ≤ finrank ℂ V := by
  apply block_arithmetic hn hab (plane_le U) hy ((plane_le Y).trans_eq hs)
  have hb := h.bound hp hq hr
  rw [hk,hs] at hb
  exact hb

end CriticalFeedback.Pencil
