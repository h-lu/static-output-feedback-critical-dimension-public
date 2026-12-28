module

public import Solution.FirstLimits

/-! # Separating the two secondary parity components after division by the displacement -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {γ : ℝ}

theorem lam_cases (hd : d.valid) (hm : d.moving) : lam d = 0 ∨ lam d = 1 := by
  rw [lam_eq hd hm]
  have := hd.2.2.1
  omega

theorem E_coprime (hd : d.valid) (hm : d.moving) : IsCoprime (E d) (Q d) := by
  obtain ⟨hj,hw,hc⟩ := shapes hd hm
  rw [hj,hw] at hc
  exact (isCoprime_expand (by decide : 2 ≠ 0)).mp hc.of_mul_right_right

theorem Q_ne (hd : d.valid) (hm : d.moving) : Q d ≠ 0 := by
  have hw := (targets hd hm 0).2.2.2
  rw [(shapes hd hm).2.1] at hw
  exact mt sqSub_eq_zero.mpr (right_ne_zero_of_mul hw)

theorem half_separation (hd : d.valid) (hm : d.moving) :
    separated ((layout d).j₀/2) ((layout d).w₀/2) (fun _ => E d) (fun _ => Q d) := by
  apply separated.of_limits (Converges.constant _) (Converges.constant _)
    (node_degrees hd hm).1.ne_zero (Q_ne hd hm) (E_coprime hd hm)
  have h := w₀_lt hd hm
  rw [(shapes hd hm).1,sqSub_degree] at h
  exact .inr (by omega)

theorem oddProduct {l : ℕ} (hl : l = 0 ∨ l = 1) (p r : RPoly) :
    oddPart (X^l*sqSub p*r) = p * parity (1-l) r := by
  rw [oddPart_mul]
  rcases hl with rfl|rfl <;> simp [parity]

theorem odd_correction (f : ℝ → RPoly) (γ q : ℝ) (r : RPoly) :
    C (δ q)⁻¹ * oddPart (f (center γ q)*r) - oddPart (slope f γ q*r) =
      C (δ q)⁻¹ * oddPart (f 0*r) := by
  rw [slope,mul_assoc,sub_mul,oddPart_C_mul,oddPart_sub,mul_sub,sub_sub_cancel]

@[expose] def formCorrection (d : Size) (γ q : ℝ) (a : FirstData (layout d)) :=
  scaleM (C (δ q)⁻¹) (mpart 1 (divided q a.v.U)) -
    mpart 1 (scaleM (slope (J d) γ q) a.MJ) - mpart 1 (scaleM (slope (W d) γ q) a.MW)

theorem first.formCorrection {q : ℝ} {u : Bool} {a : FirstData (layout d)}
    (h : first d γ q u a) (hd : d.valid) (hm : d.moving) :
    Move.formCorrection d γ q a =
      scaleM (E d) (scaleM (C (δ q)⁻¹) (mpart 1 a.MJ)) +
      scaleM (Q d) (scaleM (C (δ q)⁻¹) (mpart (1-lam d) a.MW)) := by
  rw [Move.formCorrection,h.divided (Move.valid hd hm)]
  ext i j : 1
  change C (δ q)⁻¹ * oddPart (J d (center γ q)*a.MJ i j + W d (center γ q)*a.MW i j) -
    oddPart (slope (J d) γ q*a.MJ i j) - oddPart (slope (W d) γ q*a.MW i j) =
    E d * (C (δ q)⁻¹ * oddPart (a.MJ i j)) +
    Q d * (C (δ q)⁻¹ * parity (1-lam d) (a.MW i j))
  rw [oddPart_add,mul_add,show ∀ x y z t : RPoly, x+y-z-t = (x-z)+(y-t) by intros;ring,
    odd_correction,odd_correction,(shapes hd hm).1,(shapes hd hm).2.1,
    oddProduct (lam_cases hd hm),oddPart_mul,evenPart_sqSub,oddPart_sqSub,zero_mul,add_zero]
  ring

variable {q : ℕ → ℝ} {u : ℕ → Bool} {a : ℕ → FirstData (layout d)}
  {U : Vec (layout d).n} {A B : Form (layout d).n}

theorem formCorrection_limit (hd : d.valid) (hm : d.moving) (hq : Tendsto q atTop (𝓝 (-1)))
    (ha : ∀ i, first d γ (q i) (u i) (a i))
    (hu : vlim (layout d).h (fun i => (a i).v.U) U)
    (hj : mlim (layout d).j₀ (fun i => (a i).MJ) A)
    (hw : mlim (layout d).w₀ (fun i => (a i).MW) B) :
    ∃ k, mlim k (fun i => formCorrection d γ (q i) (a i))
      (variation (part 0 U) (part 1 U) -
        mpart 1 (scaleM (C γ*(X*sqSub (K d))) A) - mpart 1 (scaleM (C γ*dotW d) B)) := by
  have hv := fun i => (ha i).valid
  have ht := limit_punctured hq hv
  obtain ⟨_,_,hJ,hW⟩ := target_limits hd hm γ
  have hx := (wedgeVariation _ _ _ _ _ hv hq hu).2
  exact ⟨_,(hx.sub ((hj.mul (hJ.along ht)).part 1)).sub ((hw.mul (hW.along ht)).part 1)⟩

theorem forms_compact (hd : d.valid) (hm : d.moving) (hq : Tendsto q atTop (𝓝 (-1)))
    (ha : ∀ i, first d γ (q i) (u i) (a i))
    (hu : vlim (layout d).h (fun i => (a i).v.U) U) :
    let s := layout d
    ∃ (φ : ℕ → ℕ) (A B D H : Form s.n), StrictMono φ ∧
      mlim s.j₀ (fun i => (a (φ i)).MJ) A ∧ mlim s.w₀ (fun i => (a (φ i)).MW) B ∧
      mlim s.j₀ (fun i => scaleM (C (δ (q (φ i)))⁻¹) (mpart 1 (a (φ i)).MJ)) D ∧
      mlim s.w₀ (fun i => scaleM (C (δ (q (φ i)))⁻¹) (mpart (1-lam d) (a (φ i)).MW)) H := by
  have hv := fun i => (ha i).valid
  have ht := limit_punctured hq hv
  obtain ⟨hj,hw,_⟩ := target_limits hd hm γ
  obtain ⟨_,_,hJ,hW⟩ := targets hd hm 0
  have hs := separated.of_limits (a := (layout d).j₀) (hj.along ht) (hw.along ht)
    hJ hW (shapes hd hm).2.2 (.inr (w₀_lt hd hm))
  obtain ⟨φ,A,B,hφ,hA,hB⟩ := hs.compact (fun i => (ha i).grades.2.1) (fun i => (ha i).grades.2.2)
    (wedgeVariation _ _ _ _ _ hv hq hu).1 (fun i => (ha i).divided (Move.valid hd hm))
  obtain ⟨_,hr⟩ := formCorrection_limit hd hm (hq.comp hφ.tendsto_atTop) (fun i => ha (φ i))
    (hu.along hφ) hA hB
  obtain ⟨ψ,D,H,hψ,hD,hH⟩ := (half_separation hd hm).compact
    (fun i => ((ha (φ i)).grades.2.1.part 1).scale (δ (q (φ i)))⁻¹)
    (fun i => ((ha (φ i)).grades.2.2.part (1-lam d)).scale (δ (q (φ i)))⁻¹)
    hr (fun i => (ha (φ i)).formCorrection hd hm)
  exact ⟨_,A,B,D,H,hφ.comp hψ,hA.along hψ,hB.along hψ,
    hD.raise (Nat.div_le_self _ _),hH.raise (Nat.div_le_self _ _)⟩

end CriticalFeedback.Dilation.Move
