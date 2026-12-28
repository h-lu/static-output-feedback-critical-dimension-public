module

public import Solution.RealMaps
public import Solution.SquarePencil

/-!
# Testing a real pencil on an arbitrary frame

The state and the ambient coordinates of a column are read by two maps.
The second ranges in the testing plane. No chart hypothesis is used.
-/

public section
noncomputable section
open Module Matrix
namespace CriticalFeedback.Pencil

variable {E F G Z : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] [AddCommGroup Z] [Module ℝ Z]

@[expose] def Expands (P Q : E →ₗ[ℝ] F) (R : G →ₗ[ℝ] F) (Y : Submodule ℝ G) : Prop :=
  ∀ (U : Submodule ℝ E) (V : Submodule ℝ F),
    Set.MapsTo P U V → Set.MapsTo Q U V → Set.MapsTo R Y V →
    finrank ℝ U + finrank ℝ Y ≤ finrank ℝ V

structure Good (m : ℕ) (P Q : E →ₗ[ℝ] F) (R : G →ₗ[ℝ] F) : Prop where
  inj : Function.Injective Q
  surj : Function.Surjective (Q.coprod R)
  growth : ∀ Y : Submodule ℝ G, finrank ℝ Y = m → Expands P Q R Y
  avoids : ∀ Y : Submodule ℝ G, finrank ℝ Y = m → ¬ NilTest P Q R Y

theorem FreePair.good {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype σ] [DecidableEq σ] {P Q : Matrix κ ι ℂ} {R : Matrix κ σ ℂ}
    (h : FreePair P Q R) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hn : Fintype.card ι = 2*a*b) (hk : Fintype.card κ = Fintype.card ι + a)
    (hs : Fintype.card σ = a+b) :
    Good (2*a) (P.toLin'.restrictScalars ℝ) (Q.toLin'.restrictScalars ℝ)
      (R.toLin'.restrictScalars ℝ) := by
  refine ⟨h.first.inj (by omega),h.first.surj (by omega),?_,?_⟩
  · intro Y hy U V hp hq hr
    have he := h.growth hab hn hk hs (doubled_balanced U) (doubled_balanced V)
      (doubled_balanced Y) ((doubled_dim _).trans hy)
      (maps_doubled hp) (maps_doubled hq) (maps_doubled hr)
    rwa [doubled_dim,doubled_dim,← hy] at he
  · intro Y hy ht
    exact h.no_nil ha (ha.trans_le hab) hn hs (doubled_balanced Y)
      ((doubled_dim _).trans hy) ht.doubled_test

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    {P Q : E →ₗ[ℝ] F} {R : G →ₗ[ℝ] F} {Y : Submodule ℝ G}

theorem Expands.unique (h : Expands P Q R Y) (U : Submodule ℝ E)
    (hq : ∀ x ∈ U, ∃ u ∈ U, ∃ y ∈ Y, Q x = P u + R y) :
    ∀ x ∈ U, ∀ y ∈ Y, P x + R y = 0 → x = 0 ∧ y = 0 := by
  let T := (P.domRestrict U).coprod (R.domRestrict Y)
  have he := h U (LinearMap.range T)
    (fun x hx => ⟨(⟨x,hx⟩,0),by simp [T]⟩)
    (by
      intro x hx
      obtain ⟨u,hu,y,hy,he⟩ := hq x hx
      exact ⟨(⟨u,hu⟩,⟨y,hy⟩),he.symm⟩)
    (fun y hy => ⟨(0,⟨y,hy⟩),by simp [T]⟩)
  rw [← finrank_prod] at he
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm he T.finrank_range_le)).mpr T.surjective_rangeRestrict
  intro x hx y hy hz
  have hh : ((⟨x,hx⟩,⟨y,hy⟩) : U × Y) = 0 :=
    hi (by rw [map_zero]; exact Subtype.ext hz)
  exact ⟨congrArg (fun z : U × Y => z.1.val) hh,congrArg (fun z : U × Y => z.2.val) hh⟩

theorem Expands.chain (h : Expands P Q R Y)
    (x : ℕ → E) (y : ℕ → G) (hy : ∀ i, y i ∈ Y)
    (hz : P (x 0) + R (y 0) = 0)
    (hr : ∀ i, P (x (i+1)) + R (y (i+1)) + Q (x i) = 0) :
    ∀ i, x i = 0 ∧ y i = 0 := by
  let U := Submodule.span ℝ (Set.range x)
  have hu (i : ℕ) : x i ∈ U := Submodule.subset_span (Set.mem_range_self i)
  have hq : ∀ z ∈ U, ∃ u ∈ U, ∃ v ∈ Y, Q z = P u + R v := by
    intro z hZ
    induction hZ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      refine ⟨_,U.neg_mem (hu (i+1)),_,Y.neg_mem (hy (i+1)),?_⟩
      rw [map_neg,map_neg,← neg_add]
      exact eq_neg_of_add_eq_zero_right (hr i)
    | zero => exact ⟨_,U.zero_mem,_,Y.zero_mem,by simp⟩
    | add z w _ _ ha hb =>
      obtain ⟨u,hu,v,hv,he⟩ := ha
      obtain ⟨u',hu',v',hv',he'⟩ := hb
      exact ⟨_,U.add_mem hu hu',_,Y.add_mem hv hv',by rw [map_add,he,he',map_add,map_add];abel⟩
    | smul c z _ ha =>
      obtain ⟨u,hu,v,hv,he⟩ := ha
      exact ⟨_,U.smul_mem c hu,_,Y.smul_mem c hv,by rw [map_smul,he,smul_add,map_smul,map_smul]⟩
  intro i
  induction i with
  | zero => exact h.unique U hq _ (hu _) _ (hy _) hz
  | succ i ih =>
    apply h.unique U hq _ (hu _) _ (hy _)
    simpa only [ih.1,map_zero,add_zero] using hr i

theorem Expands.nil (h : Expands P Q R Y) (π : Z →ₗ[ℝ] E) (hs : Function.Surjective π)
    {N : Module.End ℝ Z} (hn : IsNilpotent N)
    (he : ∀ z, ∃ y ∈ Y, Q (π z) = P (π (N z)) + R y) : NilTest P Q R Y := by
  obtain ⟨s,hs'⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hπ (x : E) : π (s x) = x := LinearMap.congr_fun hs' x
  let M := π.comp (N.comp s)
  have hm (x : E) : ∃ y ∈ Y, Q x = P (M x) + R y := by
    have hh := he (s x)
    rwa [hπ] at hh
  have hi (x : E) (y : G) (hy : y ∈ Y) (hz : P x + R y = 0) : x = 0 := by
    apply (h.unique ⊤ _ x Submodule.mem_top y hy hz).1
    exact fun u _ => ⟨M u,Submodule.mem_top,hm u⟩
  have hcomm (z) : M (π z) = π (N z) := by
    obtain ⟨y,hy,h₁⟩ := he z
    obtain ⟨v,hv,h₂⟩ := hm (π z)
    apply sub_eq_zero.mp
    apply hi _ _ (Y.sub_mem hv hy)
    rw [map_sub,map_sub,sub_add_sub_comm,← h₂,← h₁,sub_self]
  refine ⟨M,?_,hm,hi⟩
  obtain ⟨n,hn⟩ := hn
  have hp (k : ℕ) (z : Z) : (M ^ k) (π z) = π ((N ^ k) z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,hcomm]
      rfl
  refine ⟨n,LinearMap.ext fun x => ?_⟩
  obtain ⟨z,rfl⟩ := hs x
  rw [hp,hn,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]


theorem Good.positive {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (h : Good m P Q R) (A B : Matrix ι ι ℝ)
    (J : (ι → ℝ) →ₗ[ℝ] F) (π : (ι → ℝ) →ₗ[ℝ] E) (ρ : (ι → ℝ) →ₗ[ℝ] G)
    (hs : Function.Surjective π) (hi : ∀ z, π z = 0 → ρ z = 0 → z = 0)
    (hd : finrank ℝ (LinearMap.range ρ) = m)
    (ha : ∀ z, J (A.toLin' z) = P (π z) + R (ρ z))
    (hb : ∀ z, J (B.toLin' z) = Q (π z)) :
    0 < (pencil A B).det.natDegree := by
  have hg := h.growth _ hd
  by_contra! he
  by_cases hz : (pencil A B).det = 0
  · obtain ⟨v,hv,h₀,hr⟩ := singular_chain hz
    have hu := hg.chain (π ∘ v) (ρ ∘ v) (fun i => LinearMap.mem_range_self ρ (v i))
      (by rw [Function.comp_apply,Function.comp_apply,← ha,h₀,map_zero])
      (by
        intro i
        simp only [Function.comp_apply,← ha,← hb,← map_add,hr,map_zero])
    exact hv (funext fun i => hi _ (hu i).1 (hu i).2)
  · obtain ⟨N,hn,hn'⟩ := constant_nil hz (Nat.eq_zero_of_le_zero he)
    apply h.avoids _ hd
    refine hg.nil π hs hn fun z => ⟨_,LinearMap.mem_range_self ρ (N z),?_⟩
    rw [← ha,hn',hb]

end CriticalFeedback.Pencil

