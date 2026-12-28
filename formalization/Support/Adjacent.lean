module

public import Support.Quadrature

/-! # Adjacent determinants, their common covector and the deleted forms, §9 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation

structure Lists where
  f : ℕ
  g : ℕ
  dF : ℕ
  dG : ℕ

def Lists.n (s : Lists) := s.f+s.g+1
def Lists.valid (s : Lists) : Prop :=
  1 ≤ s.f ∧ 1 ≤ s.g ∧ s.f ≤ s.dF ∧ s.g ≤ s.dG
def Lists.pow (s : Lists) := ν s.f s.g
def Lists.h (s : Lists) := s.f*(s.dF+1-s.f)+s.g*(s.dG+1-s.g)
def Lists.ΔF (s : Lists) : ℤ := (s.dF:ℤ)-2*s.f
def Lists.ΔG (s : Lists) : ℤ := (s.dG:ℤ)-2*s.g
def Lists.jGrade (s : Lists) := s.h+s.dF-2*s.f
def Lists.wGrade (s : Lists) := s.h+s.dG-2*s.g
def Lists.j₀ (s : Lists) := s.h+2*s.f-s.dF-2
def Lists.w₀ (s : Lists) := s.h+2*s.g-s.dG-2
def Lists.H (s : Lists) := s.h/2
def Lists.H' (s : Lists) := (s.h-1)/2

def unitV {n : ℕ} (i : Fin n) : Vec n := fun j => if i = j then 1 else 0
def constV {n : ℕ} (Y : Fin n → ℝ) : Vec n := C ∘ Y
def scaleV {n : ℕ} (a : RPoly) (Y : Vec n) : Vec n := fun j => a * Y j
def scaleM {n : ℕ} (a : RPoly) (T : Form n) : Form n := T.map (fun p => a*p)
def vCoeff {n : ℕ} (Y : Vec n) (k : ℕ) : Fin n → ℝ := fun j => (Y j).coeff k
def dil {n : ℕ} (q : ℝ) (Y : Vec n) : Vec n := dilate q ∘ Y
def step {n : ℕ} (q : ℝ) (Y : Vec n) (j : ℕ) := dil (q^j) Y
def parity (i : ℕ) (p : RPoly) := if i = 0 then evenPart p else oddPart p
def part {n : ℕ} (i : ℕ) (Y : Vec n) := parity i ∘ Y
def mpart {n : ℕ} (i : ℕ) (T : Form n) := T.map (parity i)
def sqV {n : ℕ} (Y : Vec n) := sqSub ∘ Y
def sqM {n : ℕ} (T : Form n) := T.map sqSub
def deriv {n : ℕ} (Y : Vec n) (j : ℕ) : Vec n := fun i => (fun f => derivative f)^[j] (Y i)

def applyV {n : ℕ} (U Y : Vec n) := ∑ i, U i * Y i
def insertV {n : ℕ} (A : Form n) (Y : Vec n) : Vec n := vecMul Y A
def test {n : ℕ} (A : Form n) (Y Z : Vec n) := applyV (insertV A Y) Z
def wedge {n : ℕ} (R S : Vec n) : Form n := Matrix.of fun i j => R i * S j - R j * S i
def wedgeZero {n : ℕ} (U : Vec n) (A : Form n) : Prop :=
  ∀ i j k, U i * A j k - U j * A i k + U k * A i j = 0
def variation {n : ℕ} (R S : Vec n) : Form n :=
  wedge R (deriv R 1) - scaleM X (wedge S (deriv S 1))
def divided {n : ℕ} (q : ℝ) (U : Vec n) : Form n :=
  (wedge U (dil q U)).map (fun p => p /ₘ X)
def isometry {n : ℕ} (U : Vec n) : Prop :=
  ∀ x : Fin n → ℝ, coeffNorm (applyV U (constV x))^2 = ∑ i, (x i)^2

/-- Actual input rows and three independent nonzero scalars, with both moving
target polynomials recorded. No limit or nonvanishing conclusion is a field. -/
structure Sample (s : Lists) where
  rows : Generators s.n
  σ : ℝ
  α : ℝ
  β : ℝ
  J : RPoly
  W : RPoly

def common (s : Lists) (q : ℝ) (H : Generators s.n) (Y : Vec s.n) : RPoly :=
  (Matrix.of fun (i : Fin s.n) j =>
    if i.val < s.f then step q H.F i.val j
    else if i.val < s.f+s.g then step q H.G (i.val-s.f) j else Y j).det

def covector (s : Lists) (q : ℝ) (x : Sample s) : Vec s.n :=
  fun i => C x.σ * (common s q x.rows (unitV i) /ₘ X^s.pow)

def sampleAt (s : Lists) (q : ℝ) (x : Sample s) : Prop :=
  paired s.dF s.dG x.rows ∧ x.σ ≠ 0 ∧ x.α ≠ 0 ∧ x.β ≠ 0 ∧
  let U := covector s q x
  applyV U (step q x.rows.F s.f) = C x.α * X^s.f * x.J ∧
  applyV U (step q x.rows.G s.g) = C x.β * X^s.g * x.W

def tendsTo (s : Lists) (q : ℝ) (J W : RPoly) (x : ℕ → Sample s) : Prop :=
  (∀ i, sampleAt s q (x i)) ∧
  PolyLimit s.jGrade (fun i => (x i).J) J ∧ PolyLimit s.wGrade (fun i => (x i).W) W

def simultaneous (s : Lists) (q : ℝ) (J W : RPoly) : Prop :=
  ∃ x, tendsTo s q J W x

def CommonGrades : Prop :=
  ∀ (s : Lists) (q : ℝ) (x : Sample s), s.valid → validQ q → sampleAt s q x →
    let U := covector s q x
    (∀ Y, X^s.pow * applyV U Y = C x.σ * common s q x.rows Y) ∧
    (∀ i < s.f, applyV U (step q x.rows.F i) = 0) ∧
    (∀ i < s.g, applyV U (step q x.rows.G i) = 0) ∧
    gradeV s.h U ∧ grade s.jGrade x.J ∧ grade s.wGrade x.W

def reverseRows (s : Lists) (H : Generators s.n) : Generators s.n :=
  ⟨reflect s.dF ∘ H.F, reflect s.dG ∘ H.G⟩

def ReverseLists : Prop :=
  ∀ (s : Lists) (q : ℝ), s.valid → validQ q →
    (∀ x : Sample s, sampleAt s q x →
      ∃ y : Sample s, sampleAt s q⁻¹ y ∧ y.rows = reverseRows s x.rows ∧
        covector s q⁻¹ y = reflect s.h ∘ covector s q x ∧
        y.J = reflect s.jGrade x.J ∧ y.W = reflect s.wGrade x.W) ∧
    ∀ J W, simultaneous s q J W →
      simultaneous s q⁻¹ (reflect s.jGrade J) (reflect s.wGrade W)

def IsometricNormalization : Prop :=
  ∀ (s : Lists) (q : ℝ) (J W : RPoly), s.valid → validQ q → J ≠ 0 → W ≠ 0 →
    simultaneous s q J W →
    ∃ x, tendsTo s q J W x ∧ ∀ i, isometry (covector s q (x i))

/-- The first k shifts begin at 1, as do the next l shifts. -/
def deleted {n : ℕ} (k l a : ℕ) (q : ℝ) (H : Generators n) (Y Z : Vec n) : RPoly :=
  (Matrix.of fun (i : Fin n) j =>
    if i.val < k then step q H.F (i.val+1) j
    else if i.val < k+l then step q H.G (i.val-k+1) j
    else if i.val = k+l then Y j else Z j).det /ₘ X^a

def MJ (s : Lists) (q : ℝ) (x : Sample s) : Form s.n :=
  Matrix.of fun i j => C (sign s.g * x.σ * x.α / q^s.pow) *
    deleted (s.f-1) s.g (s.pow+1-s.f) q x.rows (unitV i) (unitV j)

def MW (s : Lists) (q : ℝ) (x : Sample s) : Form s.n :=
  Matrix.of fun i j => C (x.σ * x.β / q^s.pow) *
    deleted s.f (s.g-1) (s.pow+1-s.g) q x.rows (unitV i) (unitV j)

def DeletionIdentity : Prop :=
  ∀ (s : Lists) (q : ℝ) (x : Sample s), s.valid → validQ q → sampleAt s q x →
    let U := covector s q x
    let A := MJ s q x
    let B := MW s q x
    divided q U = scaleM x.J A + scaleM x.W B ∧
    wedgeZero (dil q U) A ∧ wedgeZero (dil q U) B ∧
    gradeM s.j₀ A ∧ gradeM s.w₀ B ∧
    (∀ i, 1 ≤ i → i < s.f → insertV A (step q x.rows.F i) = 0) ∧
    (∀ i, 1 ≤ i → i ≤ s.g → insertV A (step q x.rows.G i) = 0) ∧
    (∀ i, 1 ≤ i → i ≤ s.f → insertV B (step q x.rows.F i) = 0) ∧
    (∀ i, 1 ≤ i → i < s.g → insertV B (step q x.rows.G i) = 0)

def costs {n : ℕ} (T : Form n) (a d k : ℕ) (Y : Vec n) : Prop :=
  ∀ (π j : ℕ) (c : ℝ), π ≤ 1 →
    let V := scaleV (C c) (deriv (part π Y) j)
    let r := (2*j+π : ℕ)
    gradeV ((a:ℤ)+d-k-r) (insertV T (sqV V)) ∧
    grade ((a:ℤ)+2*d-(2*(k:ℤ)+1)-2*r-2) (test T (sqV V) (sqV (deriv V 1)))

def InsertionCosts : Prop :=
  ∀ (s : Lists) (q : ℝ) (x : Sample s), s.valid → validQ q → sampleAt s q x →
    costs (MJ s q x) s.j₀ s.dF (s.f-1) x.rows.F ∧
    costs (MJ s q x) s.j₀ s.dG s.g x.rows.G ∧
    costs (MW s q x) s.w₀ s.dF s.f x.rows.F ∧
    costs (MW s q x) s.w₀ s.dG (s.g-1) x.rows.G

end CriticalFeedback.Dilation
