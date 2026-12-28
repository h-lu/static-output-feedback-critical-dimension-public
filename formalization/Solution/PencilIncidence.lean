module

public import Solution.FreeParameters

/-!
# Incidence inequalities for three simultaneous linear maps

Differentiate the inclusions on the source, the target and the testing
plane. A derivation fixing all three planes induces zero on each restricted
map modulo the target. The estimate therefore uses only linear algebra.
-/

public section
noncomputable section
open Module
namespace CriticalFeedback.Pencil

section Linear
variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]

theorem factors (f : E →ₗ[ℂ] F) (g : E →ₗ[ℂ] G) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ B : F →ₗ[ℂ] G, ∀ x, B (f x) = g x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨B,hB⟩ := (g.comp s).exists_extend
  refine ⟨B,fun x => ?_⟩
  have he : f (s (f.rangeRestrict x)) = f x := congrArg Subtype.val
    (LinearMap.congr_fun hs (f.rangeRestrict x))
  have he' := h (show s (f.rangeRestrict x) - x ∈ LinearMap.ker f by
    rw [LinearMap.mem_ker,map_sub,he,sub_self])
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at he'
  exact (LinearMap.congr_fun hB (f.rangeRestrict x)).trans he'

theorem count [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
    (f : E →ₗ[ℂ] F) (g : E →ₗ[ℂ] G) (W : Submodule ℂ G)
    (h : ∀ x, f x = 0 → g x = 0) (hs : ∀ z ∈ W, ∃ x, g x = z) :
    finrank ℂ W ≤ finrank ℂ F := by
  obtain ⟨B,hB⟩ := factors f g (fun x hx => h x hx)
  apply le_trans _ B.finrank_range_le
  apply Submodule.finrank_mono
  intro z hz
  obtain ⟨x,rfl⟩ := hs z hz
  exact ⟨_,hB x⟩

theorem product_dim (U : Submodule ℂ E) (V : Submodule ℂ F)
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] :
    finrank ℂ (U.prod V) = finrank ℂ U + finrank ℂ V := by
  rw [← Module.finrank_prod]
  exact (Submodule.prodEquiv U V).finrank_eq

theorem vec_dim [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] :
    finrank ℂ (E × F) = finrank ℂ E + finrank ℂ F := Module.finrank_prod

end Linear

abbrev Space (ι : Type) := ι → ℂ
abbrev Plane (ι : Type) := Submodule ℂ (Space ι)
abbrev L (ι κ : Type) := Space ι →ₗ[ℂ] Space κ

variable {ι κ σ : Type}

@[expose] def dv (D : Diff) (x : Space ι) : Space ι := fun i => D (x i)

theorem dv_add (D : Diff) (x y : Space ι) : dv D (x+y) = dv D x + dv D y :=
  funext fun _ => map_add _ _ _

theorem dv_smul (D : Diff) (a : ℂ) (x : Space ι) : dv D (a • x) = a • dv D x + D a • x := by
  funext i
  exact (D.leibniz a (x i)).trans (by simp only [smul_eq_mul,Pi.add_apply,Pi.smul_apply,dv];ring)

theorem dv_plus (D E : Diff) (x : Space ι) : dv (D+E) x = dv D x + dv E x := rfl

theorem dv_scale (c : ℂ) (D : Diff) (x : Space ι) : dv (c • D) x = c • dv D x := rfl

abbrev Motion (U : Plane ι) (V : Plane κ) := U →ₗ[ℂ] Space κ ⧸ V

@[expose] def tangent (U : Plane ι) : Diff →ₗ[ℂ] Motion U U where
  toFun D := {
    toFun := fun x => U.mkQ (dv D x.val)
    map_add' := by intro x y; rw [Submodule.coe_add,dv_add,map_add]
    map_smul' := by
      intro c x
      have hz : U.mkQ x.val = 0 := (Submodule.Quotient.mk_eq_zero _).mpr x.property
      rw [Submodule.coe_smul_of_tower,dv_smul,map_add,map_smul,map_smul,hz,smul_zero,add_zero]
      rfl }
  map_add' := by
    intro D E
    ext x
    exact map_add U.mkQ (dv D x.val) (dv E x.val)
  map_smul' := by
    intro c D
    ext x
    exact map_smul U.mkQ c (dv D x.val)

theorem tangent_zero {U : Plane ι} {D : Diff} (h : tangent U D = 0)
    {x : Space ι} (hx : x ∈ U) : dv D x ∈ U :=
  (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h ⟨x,hx⟩)

@[expose] def variation (T : L ι κ) : Diff →ₗ[ℂ] L ι κ where
  toFun D := {
    toFun := fun x => dv D (T x) - T (dv D x)
    map_add' := by
      intro x y
      rw [map_add, dv_add, dv_add,map_add,add_sub_add_comm]
    map_smul' := by
      intro a x
      rw [map_smul,dv_smul,dv_smul,map_add,map_smul,map_smul,add_sub_add_right_eq_sub,
        smul_sub]
      rfl }
  map_add' := by
    intro D E
    ext x i
    change (dv (D+E) (T x) - T (dv (D+E) x)) i = _
    rw [dv_plus,dv_plus,map_add,add_sub_add_comm]
    rfl
  map_smul' := by
    intro a D
    ext x i
    change (dv (a • D) (T x) - T (dv (a • D) x)) i = _
    rw [dv_scale,dv_scale,map_smul,← smul_sub]
    rfl

theorem variation_apply (T : L ι κ) (D : Diff) (x : Space ι) :
    variation T D x = dv D (T x) - T (dv D x) := rfl

@[expose] def restrict (U : Plane ι) (V : Plane κ) : L ι κ →ₗ[ℂ] Motion U V where
  toFun T := V.mkQ.comp (T.comp U.subtype)
  map_add' := by intro T S; ext x; exact map_add V.mkQ (T x.val) (S x.val)
  map_smul' := by intro c T; ext x; exact map_smul V.mkQ c (T x.val)

theorem restrict_surj (U : Plane ι) (V : Plane κ) : Function.Surjective (restrict U V) := by
  intro A
  obtain ⟨B,hB⟩ := A.exists_extend
  obtain ⟨s,hs⟩ := V.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr V.mkQ_surjective)
  refine ⟨s.comp B,?_⟩
  change V.mkQ.comp ((s.comp B).comp U.subtype) = _
  rw [← LinearMap.comp_assoc,← LinearMap.comp_assoc,hs,LinearMap.id_comp,hB]

theorem restrict_zero {T : L ι κ} {U : Plane ι} {V : Plane κ} {D : Diff}
    (ht : Set.MapsTo T U V) (hu : tangent U D = 0) (hv : tangent V D = 0) :
    restrict U V (variation T D) = 0 := by
  ext x
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (V.sub_mem (tangent_zero hv (ht x.property)) (ht (tangent_zero hu x.property)))

set_option backward.isDefEq.respectTransparency false in
theorem incidence_bound [Fintype ι] [Fintype κ] [Fintype σ]
    (U : Plane ι) (V : Plane κ) (Y : Plane σ)
    (u : Submodule ℂ (Motion U U)) (v : Submodule ℂ (Motion V V))
    (y : Submodule ℂ (Motion Y Y)) (a : Submodule ℂ (Motion U V))
    (c : Submodule ℂ (Motion Y V))
    (hu : ∀ D, tangent U D ∈ u) (hv : ∀ D, tangent V D ∈ v) (hy : ∀ D, tangent Y D ∈ y)
    (P Q : L ι κ) (R : L σ κ)
    (hp : Set.MapsTo P U V) (hq : Set.MapsTo Q U V) (hr : Set.MapsTo R Y V)
    (h : ∀ A ∈ a, ∀ B ∈ a, ∀ C ∈ c, ∃ D : Diff,
      restrict U V (variation P D) = A ∧ restrict U V (variation Q D) = B ∧
      restrict Y V (variation R D) = C) :
    finrank ℂ a + finrank ℂ a + finrank ℂ c ≤ finrank ℂ u + finrank ℂ v + finrank ℂ y := by
  let f := (((tangent U).codRestrict u hu).prod ((tangent V).codRestrict v hv)).prod
    ((tangent Y).codRestrict y hy)
  let g := ((((restrict U V).comp (variation P)).prod ((restrict U V).comp (variation Q))).prod
    ((restrict Y V).comp (variation R)))
  rw [← product_dim,← product_dim]
  suffices H : finrank ℂ ((a.prod a).prod c) ≤ finrank ℂ ((u × v) × y) by
    exact H.trans_eq ((vec_dim (E := u × v) (F := y)).trans
      (congrArg (· + finrank ℂ y) (vec_dim (E := u) (F := v))))
  refine count (E := Diff) (F := (u × v) × y) (G := (Motion U V × Motion U V) × Motion Y V) f g _ ?_ ?_
  · intro D hD
    have hU : tangent U D = 0 := congrArg (fun z : (u × v) × y => z.1.1.val) hD
    have hV : tangent V D = 0 := congrArg (fun z : (u × v) × y => z.1.2.val) hD
    have hY : tangent Y D = 0 := congrArg (fun z : (u × v) × y => z.2.val) hD
    exact Prod.ext (Prod.ext (restrict_zero hp hU hV) (restrict_zero hq hU hV))
      (restrict_zero hr hY hV)
  · rintro ⟨⟨A,B⟩,C⟩ ⟨⟨ha,hb⟩,hc⟩
    obtain ⟨D,he₁,he₂,he₃⟩ := h A ha B hb C hc
    exact ⟨D,Prod.ext (Prod.ext he₁ he₂) he₃⟩

end CriticalFeedback.Pencil
