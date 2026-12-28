module

public import Solution.TwinSpaces

/-!
# Restrictions of block diagonal maps

The restriction modulo the target has two constraints. On either pure
component of the source the opposite projection must vanish modulo
the corresponding projection of the target. Both constraints can be
prescribed independently.
-/

public section
noncomputable section
open Module
namespace CriticalFeedback.Pencil

variable {ι κ : Type} (U : Plane (Twin ι)) (V : Plane (Twin κ))

@[expose] def port (V : Plane (Twin κ)) (b : Bool) :
    (Space (Twin κ) ⧸ V) →ₗ[ℂ] (Space κ ⧸ projected V b) :=
  V.mapQ (projected V b) (pick b) (Submodule.le_comap_map _ _)

theorem port_eval (b : Bool) (x : Space (Twin κ)) :
    port V b (V.mkQ x) = (projected V b).mkQ (pick b x) := rfl

theorem port_surj (b : Bool) : Function.Surjective (port V b) := by
  intro z
  obtain ⟨x,rfl⟩ := (projected V b).mkQ_surjective z
  exact ⟨V.mkQ (put b x),by rw [port_eval,pick_put]⟩

@[expose] def condition (b : Bool) :
    Motion U V →ₗ[ℂ] Motion (inside U b) (projected V (!b)) where
  toFun A := (port V (!b)).comp (A.comp (includeInside U b))
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro x
    exact map_add (port V (!b)) (A (includeInside U b x)) (B (includeInside U b x))
  map_smul' := by
    intro c A
    apply LinearMap.ext
    intro x
    exact map_smul (port V (!b)) c (A (includeInside U b x))

@[expose] def constraints := (condition U V false).prod (condition U V true)
@[expose] def allowed := LinearMap.ker (constraints U V)

theorem constraints_surj : Function.Surjective (constraints U V) := by
  rintro ⟨f,g⟩
  obtain ⟨s,hs⟩ := (port V true).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (port_surj V true))
  obtain ⟨t,ht⟩ := (port V false).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (port_surj V false))
  obtain ⟨A,hf,hg⟩ := extend_pair U (s.comp f) (t.comp g)
  refine ⟨A,Prod.ext ?_ ?_⟩ <;> apply LinearMap.ext <;> intro x
  · change port V true (A (includeInside U false x)) = f x
    rw [hf]
    exact LinearMap.congr_fun hs (f x)
  · change port V false (A (includeInside U true x)) = g x
    rw [hg]
    exact LinearMap.congr_fun ht (g x)

theorem tangent_allowed (D : Diff) : tangent U D ∈ allowed U U := by
  have h (b : Bool) : condition U U b (tangent U D) = 0 := by
    apply LinearMap.ext
    intro x
    change port U (!b) (U.mkQ (dv D (put b x.val))) = 0
    rw [port_eval,← dv_pick,pick_other,show dv D (0 : Space ι) = 0 from
      funext fun _ => map_zero _,map_zero]
  exact Prod.ext (h false) (h true)

theorem allowed_dim [Fintype ι] [Fintype κ] :
    finrank ℂ (allowed U V) +
      (finrank ℂ (inside U false) * (Fintype.card κ - finrank ℂ (projected V true)) +
       finrank ℂ (inside U true) * (Fintype.card κ - finrank ℂ (projected V false))) =
      finrank ℂ U * (Fintype.card (Twin κ) - finrank ℂ V) := by
  have h := (constraints U V).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (constraints_surj U V),finrank_top,add_comm] at h
  rw [← motion_dim U V, ← h]
  congr 1
  rw [Module.finrank_prod,motion_dim,motion_dim]
  rfl

theorem correct_lift (A : U →ₗ[ℂ] Space (Twin κ))
    (h : (V.mkQ.comp A) ∈ allowed U V) (b : Bool) :
    ∃ B : inside U b →ₗ[ℂ] V,
      ∀ x, pick (!b) (B x).val = pick (!b) (A (includeInside U b x)) := by
  have hn : condition U V b (V.mkQ.comp A) = 0 := by
    have he : constraints U V (V.mkQ.comp A) = 0 := h
    cases b
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  let p := (pick (!b)).domRestrict V
  have hc (x : inside U b) : pick (!b) (A (includeInside U b x)) ∈ LinearMap.range p := by
    rw [show p = (pick (!b)).domRestrict V from rfl,LinearMap.range_domRestrict]
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hn x)
  let B := ((pick (!b)).comp (A.comp (includeInside U b))).codRestrict (LinearMap.range p) hc
  obtain ⟨s,hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  exact ⟨s.comp B,fun x => congrArg Subtype.val (LinearMap.congr_fun hs (B x))⟩

theorem separate_lift (A : U →ₗ[ℂ] Space (Twin κ)) (b : Bool)
    (h : ∀ x, pick (!b) (A (includeInside U b x)) = 0) :
    ∃ B : L ι κ, ∀ x : U, B (pick (!b) x.val) = pick (!b) (A x) := by
  apply factors ((pick (!b)).domRestrict U) ((pick (!b)).comp A)
  rw [ker_pick]
  rintro x ⟨z,rfl⟩
  exact h z

theorem realize_motion (f : Motion U V) (hf : f ∈ allowed U V) :
    ∃ B C : L ι κ, restrict U V (blocks B C) = f := by
  obtain ⟨s,hs⟩ := V.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr V.mkQ_surjective)
  let A := s.comp f
  have ha : V.mkQ.comp A = f := by
    rw [show A = s.comp f from rfl,← LinearMap.comp_assoc,hs,LinearMap.id_comp]
  have h := correct_lift U V A (ha.symm ▸ hf)
  obtain ⟨L₁,h₁⟩ := h false
  obtain ⟨L₂,h₂⟩ := h true
  obtain ⟨B,hB,hC⟩ := extend_pair U L₁ L₂
  let G := A - V.subtype.comp B
  obtain ⟨T,hT⟩ := separate_lift U G true (by
    intro x
    change pick (!true) (A _ - (B _).val) = 0
    rw [map_sub,hC,h₂,sub_self])
  obtain ⟨S,hS⟩ := separate_lift U G false (by
    intro x
    change pick (!false) (A _ - (B _).val) = 0
    rw [map_sub,hB,h₁,sub_self])
  refine ⟨T,S,?_⟩
  apply LinearMap.ext
  intro x
  have he : blocks T S x.val = G x :=
    components ((pick_left _ _ _).trans (hT x)) ((pick_right _ _ _).trans (hS x))
  change V.mkQ (blocks T S x.val) = f x
  rw [he,show G x = A x - (B x).val from rfl,map_sub,
    show V.mkQ (B x).val = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (B x).property,sub_zero]
  exact LinearMap.congr_fun ha x

end CriticalFeedback.Pencil
