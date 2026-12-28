module

public import Solution.MarkTerms

/-! # Taking the alternating determinant against the target power -/

public section
noncomputable section
open Matrix Finset Polynomial
namespace CriticalFeedback.Dilation
open Bridge
variable {s j u : ℕ} {d : Size} {l : Block} {q c : ℝ} {G : Graph}

theorem Size.valid.a_lt_L (h : d.valid) : d.a < d.L := (dimensions d h).2.2.2.2.1

theorem exponent_eq (hd : d.valid) (hl : l.ok d) :
    exponentN d l = d.L + l.i + l.r - d.a := by
  have := hd.a_lt_L
  unfold Block.ok Size.m at hl
  unfold exponentN
  omega

@[expose] def alternating (x y : RF) := x * swapHom y - swapHom x * y

theorem alternating_sum {ι : Type} (S : Finset ι) (f : ι → RF) (y : RF) :
    alternating (∑ i ∈ S, f i) y = ∑ i ∈ S, alternating (f i) y := by
  simp only [alternating,map_sum,sum_mul,sum_sub_distrib]

theorem alternating_left (x y z : RF) :
    alternating (x * coverHom z) y = coverHom z * alternating x y := by
  rw [alternating,alternating,map_mul,swap_fixed]
  ring

theorem alternating_right (x y z : RF) :
    alternating x (coverHom z * y) = coverHom z * alternating x y := by
  rw [alternating,alternating,map_mul,swap_fixed]
  ring

theorem alternating_cofactor (hl : l.r = s+1) (hq : validQ q) (hg : graphData d l q c G) :
    (swapHom t - t) * coverHom (coeffB s q c G) =
      coverHom (sg s * twist q c 1 (embed G.w) * algebraMap ℝ RF G.ξ) *
        alternating (liftedDet (lowerCorner (bigH (s+1) q c G))) (t^(exponentN d l)) := by
  let H := bigH (s+1) q c G
  obtain ⟨a,b,hab⟩ := pair_exists (liftedDet (lowerCorner H))
  obtain ⟨x,y,hxy⟩ := pair_exists (liftedDet H)
  have he := (cofactor s q c G hq a b x y hab hxy).2
  have hz : alternating (liftedDet (lowerCorner H)) (liftedDet H) =
      (swapHom t - t) * coverHom (sg s * (1+sharpA s q c G * shortA s q c G).det) := by
    rw [alternating,hab,hxy,pair_cross,he]
    rfl
  have hd : coverHom (embed G.w) * liftedDet H =
      coverHom (algebraMap ℝ RF G.ξ) * t^(exponentN d l) := by
    rw [cover_embed,cover_real]
    have ht := hg.2.2.2.2
    rw [hl] at ht
    exact ht
  have hv := congrArg (alternating (liftedDet (lowerCorner H))) hd
  rw [alternating_right,hz,alternating_right] at hv
  rw [map_mul,mul_assoc (coverHom _),← hv,coeffB]
  simp only [map_mul]
  have hs : coverHom (sg s) * coverHom (sg s) = 1 := by rw [← map_mul,sg_sq,map_one]
  linear_combination - (swapHom t - t) * coverHom (embed G.w) *
    coverHom (twist q c 1 (embed G.w)) *
    coverHom (1+sharpA s q c G * shortA s q c G).det * hs

theorem alternating_term (hd : d.valid) (hl : l.r = s+1) (hok : l.ok d) (q c : ℝ) (G : Graph)
    (h : j+u ≤ s) :
    sg s * sg (s-j-u) * (twist q c 1 (embed G.w) * (t^u * Marks.grouped (cutH s q c G) j u)) =
      termCoefficient s q c G j u ∧
    alternating (t^(s-j-u)) (t^(exponentN d l)) =
      (swapHom t-t) * coverHom (sg (s-j-u) * embed (P (d.L+l.i+j+u-d.a))) := by
  constructor
  · have he : sg s * sg (s-j-u) = sg (j+u) := by
      conv_lhs => lhs;rw [show s = j+u+(s-j-u) by omega,sg_mul]
      rw [mul_assoc,sg_sq,mul_one]
    rw [he,term_eq _ _ _ _ _ _ h,mul_assoc (twist _ _ _ _)]
  have hn := exponent_eq hd hok
  have := hd.a_lt_L
  rw [alternating,power_cross (show s-j-u < exponentN d l by omega),
    show exponentN d l - (s-j-u) - 1 = d.L+l.i+j+u-d.a by omega]

end CriticalFeedback.Dilation
