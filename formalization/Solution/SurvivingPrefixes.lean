module

public import Solution.NextPivot

/-! # Returning the surviving coordinates to the original prefix determinants -/

public section
noncomputable section
open Matrix Polynomial Filter
namespace CriticalFeedback.Dilation
variable {d : Size} {l : Block} {q c : ℝ} {G : Graph} {k b : ℕ}
  {ε : ℕ → ℝ} {H : ℕ → Generators d.m} {ω : Blade (d.N+d.N) d.m}

theorem prefix_blade (d : Size) (q c ε : ℝ) (H : Generators d.m) (h : k+b=d.m) :
    blade (fullStack d.N q c ε H) (prefixIndex d.room k) =
      listMinor q c ε H (Fin.val : Fin k → ℕ) (Fin.val : Fin b → ℕ) := by
  let L : Block := ⟨k,b,0⟩
  have hp : prefixIndex d.room k = fun y => slot (initial k y) (prefixOrder d L y) :=
    funext fun y => (slot_prefix d L y).symm
  rw [hp,blade_slot,list_as_selected h]
  have he : (fun i => (prefixOrder d L i).val) =
      catIndices (m := d.m) (Fin.val : Fin k → ℕ) (Fin.val : Fin b → ℕ) := by
    funext i
    simp only [prefixOrder,L,catIndices]
    split_ifs <;> first | rfl | omega
  rw [he]

theorem extract_scale {u v : ℕ → RPoly} {f : RPoly} {n : ℕ} {a : ℝ} (ha : a ≠ 0)
    (h : PolyLimit n u (C a * f)) (he : ∀ i, ∃ b : ℝ, b ≠ 0 ∧ u i = C b * v i) :
    ∃ α : ℕ → ℝ, (∀ i, α i ≠ 0) ∧ PolyLimit n (fun i => C (α i)⁻¹ * v i) f := by
  choose b hb hu using he
  have hc := h.coeffs.C_mul (tendsto_const_nhds (x := a⁻¹))
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,C_1,one_mul] at hc
  refine ⟨fun i => (a⁻¹ * b i)⁻¹,fun i => inv_ne_zero (mul_ne_zero (inv_ne_zero ha) (hb i)),?_⟩
  have hx : (fun i => C ((a⁻¹ * b i)⁻¹)⁻¹ * v i) = fun i => C a⁻¹ * u i := by
    funext i
    rw [inv_inv,hu,← mul_assoc,map_mul]
  rw [hx]
  have hf := h.1
  rw [natDegree_C_mul ha] at hf
  exact ⟨hf,h.2.1.mono fun _ hi => (natDegree_C_mul_le _ _).trans hi,hc⟩

theorem prefix_limit (hd : d.valid) (hq : validQ q) (hf : failure d q c ε H)
    (hw : stackLimit d q c ε H ω) (hk : k+b=d.m)
    {a : ℝ} {f : RPoly} (ha : a ≠ 0) (he : ω (prefixIndex d.room k) = C a * f) :
    ∃ α : ℕ → ℝ, (∀ i, α i ≠ 0) ∧
      PolyLimit d.L (fun i => C (α i)⁻¹ * prefixPoly k b q c (H i)) f := by
  have ht := hw (prefixIndex d.room k)
  rw [he] at ht
  apply extract_scale ha ht
  intro i
  have hn := (stackRank d hd q c (ε i) (H i) hq (hf.2 i).1 (hf.2 i).2.1).2.1.ne'
  refine ⟨_ * (ε i ^ (ν k b) / q ^ (k.choose 3 + b.choose 3)),
    mul_ne_zero (inv_ne_zero hn) (div_ne_zero (pow_ne_zero _ (hf.2 i).1.ne')
      (pow_ne_zero _ hq.1.ne)),?_⟩
  dsimp only [scaledBlade]
  rw [prefix_blade d q c (ε i) (H i) hk,
    (prefixIdentity d hd q c (ε i) (H i) hq k b hk).2,← mul_assoc,map_mul]

theorem survivingPrefixes : SurvivingPrefixes := by
  intro d l q c G hd hq hg hr ε H ω hf hw hy
  obtain ⟨_,hi,_,hx,hp,hb⟩ := smallGraphs d l q c G hd hq hg (by omega)
  have ha := (dimensions d hd).2.2.1
  have ht : ω (prefixIndex d.room d.a) = C G.ξ * P d.L := by
    apply embed_injective
    have he : (graphFrame d l q c G).submatrix (prefixIndex d.room l.i) id = 1 :=
      Matrix.ext fun i j => graph_pivot d l q c G i j
    rw [← hi,hy _,he,det_one,mul_one,hp]
  obtain ⟨a,ha',he⟩ := next_minor hg.1 hr hq.1.ne c G
  have hu : ω (prefixIndex d.room (d.a+1)) = C (a*G.ξ) * P (d.L-1) := by
    apply embed_injective
    rw [← hi,hy _,he,mul_left_comm,hb,map_mul C,mul_assoc,map_mul embed (C a),embed_C]
  obtain ⟨α,hα,hj⟩ := prefix_limit hd hq hf hw (b := d.g) (by omega) (mul_ne_zero ha' hx) hu
  obtain ⟨β,hβ,hk⟩ := prefix_limit hd hq hf hw (b := d.g+1) (by omega) hx ht
  exact ⟨α,β,fun i => ⟨hα i,hβ i⟩,hj,hk⟩

end CriticalFeedback.Dilation
