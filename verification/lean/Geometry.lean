import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.Basic

open Finset

namespace AMI.Rebuild

/- This file audits the finite geometry only, not the Shannon entropy theorem. -/
abbrev Pt (K : Type*) := K × K

section
variable {K : Type*} [Field K]

def shift (o p : Pt K) : Pt K := (o.1 + p.1, o.2 + p.2)
def onLine (l p : Pt K) : Prop := p.2 = l.1 * p.1 + l.2
def line (o : Pt K) (t : K) : Pt K := (t, o.2 - t*o.1)
def lift (u : Pt K × Pt K × Pt K) : Pt K × Pt K × Pt K :=
  (u.1, shift u.1 u.2.1, shift u.1 u.2.2)
def recover (z : Pt K × Pt K × Pt K) : Pt K × Pt K × Pt K :=
  (z.1, (z.2.1.1-z.1.1,z.2.1.2-z.1.2), (z.2.2.1-z.1.1,z.2.2.2-z.1.2))

theorem lift_injective : Function.Injective (lift (K:=K)) := by
  have ha : Function.LeftInverse (recover (K:=K)) lift := by
    intro x
    simp [recover, lift, shift]
  exact ha.injective

theorem on_anchor (o : Pt K) (t : K) : onLine (line o t) o := by
  simp only [onLine, line]
  ring

theorem on_displacement (o : Pt K) (t x y : K) (h : t*x=y) :
    onLine (line o t) (shift o (x,y)) := by
  simp only [onLine, line, shift]
  rw [← h]
  ring

theorem crossed_geometry (o : Pt K) (x y u v : K)
    (hx : x ≠ 0) (hv : v ≠ 0) (h : x*y=u*v) :
    v/x ≠ 0 ∧ onLine (line o (v/x)) o ∧
    onLine (line o (v/x)) (shift o (x,v)) ∧ onLine (line o (v/x)) (shift o (u,y)) := by
  refine ⟨div_ne_zero hv hx, on_anchor o _, on_displacement _ _ _ _ (div_mul_cancel₀ v hx),
    on_displacement _ _ _ _ ?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_eq_iff hx).mpr (by rw [mul_comm v u, ← h, mul_comm x y])

variable [DecidableEq K]

def possibleLines (A B : Finset K) : Finset (Pt K) :=
  ((B ×ˢ A) ×ˢ (B ×ˢ A)).image (fun z => line z.1 (z.2.1/z.2.2))

theorem possibleLines_card (A B : Finset K) :
    (possibleLines A B).card ≤ (B.card * A.card)^2 := by
  unfold possibleLines
  refine le_trans card_image_le ?_
  simp [card_product, pow_two]

def hits (l : Pt K) (P : Finset (Pt K)) : Finset (Pt K) :=
  P.filter (fun p => p.2 = l.1 * p.1 + l.2)

theorem slice_card (l : Pt K) (hn : l.1 ≠ 0) (A B : Finset K) :
    (hits l (A ×ˢ B)).card ^ 2 ≤ A.card * B.card := by
  have h₁ : (hits l (A ×ˢ B)).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq heq
      apply Prod.ext heq
      rw [(mem_filter.mp hp).2, (mem_filter.mp hq).2, heq]
  have h₂ : (hits l (A ×ˢ B)).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).2
    · intro p hp q hq heq
      refine Prod.ext ?_ heq
      have hh : l.1*p.1 + l.2 = l.1*q.1 + l.2 :=
        (mem_filter.mp hp).2.symm.trans (heq.trans (mem_filter.mp hq).2)
      exact mul_left_cancel₀ hn (add_right_cancel hh)
  rw [pow_two]
  exact Nat.mul_le_mul h₁ h₂

/-- The input pair (x,v),(u,y) uses realisations (x,y),(u,v). -/
theorem count_crossed
    (A B : Finset K) (E F : Finset (Pt K))
    (W : Finset (Pt K × Pt K × Pt K))
    (hW : ∀ w ∈ W, w.1 ∈ B ×ˢ A ∧ w.2.1.1 ∈ A ∧ w.2.1.2 ∈ B ∧
      w.2.1.1 ≠ 0 ∧ w.2.1.2 ≠ 0 ∧ w.2.1.1*w.2.2.2=w.2.2.1*w.2.1.2 ∧
      shift w.1 w.2.1 ∈ E ∧ shift w.1 w.2.2 ∈ F) :
    W.card ≤ ∑ l ∈ possibleLines A B,
        (hits l (B ×ˢ A)).card * ((hits l E).card * (hits l F).card) := by
  let R := fun l => (hits l (B ×ˢ A)) ×ˢ ((hits l E) ×ˢ (hits l F))
  have sub : W.image lift ⊆ (possibleLines A B).biUnion R := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨ho, hx, hv, hx0, hv0, hc, he, hf⟩ := hW _ hw
    obtain ⟨_,h₀,h₁,h₂⟩ := crossed_geometry w.1 w.2.1.1 w.2.2.2 w.2.2.1 w.2.1.2 hx0 hv0 hc
    apply mem_biUnion.mpr
    refine ⟨line w.1 (w.2.1.2 / w.2.1.1), ?_, ?_⟩
    · exact mem_image.mpr ⟨(w.1, w.2.1.2, w.2.1.1), mem_product.mpr ⟨ho,mem_product.mpr ⟨hv,hx⟩⟩,rfl⟩
    · exact mem_product.mpr ⟨mem_filter.mpr ⟨ho,h₀⟩, mem_product.mpr
        ⟨mem_filter.mpr ⟨he,h₁⟩,mem_filter.mpr ⟨hf,h₂⟩⟩⟩
  have g := (card_le_card sub).trans card_biUnion_le
  rw [card_image_of_injective W lift_injective] at g
  simpa only [R, card_product] using g

end

section
variable {ι : Type*}

theorem move_mul_left (s : Finset ι) (n : ℕ) (f : ι → ℕ) :
    ∑ i ∈ s, n * f i = n * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp only [sum_insert h, ih, Nat.left_distrib]

theorem move_mul_right (s : Finset ι) (f : ι → ℕ) (n : ℕ) :
    ∑ i ∈ s, f i * n = (∑ i ∈ s, f i) * n := by
  simpa only [mul_comm n] using move_mul_left s n f

theorem amgm2 (x y : ℕ) : 2*x*y ≤ x^2+y^2 := by
  rcases le_total x y with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

theorem amgm3 (x y z : ℕ) : 3*(x*y*z) ≤ x^3+y^3+z^3 := by
  have d : x*y+y*z+z*x ≤ x^2+y^2+z^2 := by
    linarith [amgm2 x y, amgm2 y z, amgm2 z x]
  have g := Nat.mul_le_mul_left (x+y+z) d
  linarith

theorem expand3 (s : Finset ι) (a b c : ι → ℕ) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, (a i * b j) * c k =
    (∑ i ∈ s, a i) * (∑ j ∈ s, b j) * (∑ k ∈ s, c k) := by
  simp only [move_mul_left, move_mul_right]

theorem holder3 (s : Finset ι) (a b c : ι → ℕ) :
    (∑ i ∈ s, a i * (b i * c i))^3 ≤
    (∑ i ∈ s, a i ^ 3) * (∑ i ∈ s, b i ^ 3) * (∑ i ∈ s, c i ^ 3) := by
  let f := fun i => a i * (b i * c i)
  let A := fun i => a i ^ 3
  let B := fun i => b i ^ 3
  let C := fun i => c i ^ 3
  have aux (i j k : ι) : 3*(f i*f j*f k) ≤
      A i*B j*C k + C i*A j*B k + B i*C j*A k := by
    convert amgm3 (a i * b j * c k) (c i * a j * b k) (b i * c j * a k) using 1
    · unfold f
      ring
    · unfold A B C
      ring
  have total :
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, 3*(f i*f j*f k)) ≤
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
        (A i*B j*C k + C i*A j*B k + B i*C j*A k) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => sum_le_sum (fun k _ => aux i j k)))
  simp only [sum_add_distrib] at total
  have eq : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, 3*(f i*f j*f k)) =
       3 * (∑ i ∈ s, f i)^3 := by
    simp only [move_mul_left, move_mul_right]
    ring
  rw [eq, expand3 s A B C, expand3 s C A B, expand3 s B C A] at total
  change (∑ i ∈ s, f i)^3 ≤ (∑ i ∈ s, A i) * (∑ i ∈ s, B i) * (∑ i ∈ s, C i)
  linarith

def trunc3 (N k : ℕ) := if k < N then k^3 else 0

theorem dyadic_step (N k : ℕ) : trunc3 (N*2) k ≤
    trunc3 N k + if N ≤ k then 8*N^3 else 0 := by
  unfold trunc3
  by_cases hk : k < N
  · rw [ite_eq_left (by omega : k < N*2), ite_eq_left hk, ite_eq_right (by omega : ¬N ≤ k)]
    omega
  · rw [ite_eq_right hk, ite_eq_left (by omega : N ≤ k)]
    by_cases hu : k < N*2
    · rw [ite_eq_left hu, zero_add]
      exact (Nat.pow_le_pow_left hu.le 3).trans (by ring_nf; exact le_rfl)
    · rw [ite_eq_right hu]
      exact Nat.zero_le _

theorem moment_aux (s : Finset ι) (d : ι → ℕ) (D : ℕ)
    (hr : ∀ t : ℕ, 2 ≤ t → (s.filter (fun i => t ≤ d i)).card * t^3 ≤ D)
    (j : ℕ) :
    (∑ i ∈ s, trunc3 (2^(j+1)) (d i)) ≤ s.card + 8*j*D := by
  induction j with
  | zero =>
    have g : (∑ i ∈ s, trunc3 (2^(0+1)) (d i)) ≤ ∑ _ ∈ s, (1:ℕ) := by
      apply sum_le_sum
      intro i _
      unfold trunc3
      by_cases h : d i < 2^(0+1)
      · rw [ite_eq_left h]
        exact Nat.pow_le_pow_left (by norm_num at h; omega : d i ≤ 1) 3
      · rw [ite_eq_right h]; omega
    simpa using g
  | succ j ih =>
    let N := 2^(j+1)
    have g : (∑ i ∈ s, trunc3 (2^(j+1+1)) (d i)) ≤
        ∑ i ∈ s, (trunc3 N (d i) + if N ≤ d i then 8*N^3 else 0) := by
      apply sum_le_sum
      intro i _
      rw [pow_succ 2 (j+1)]
      exact dyadic_step N (d i)
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at g
    have hN : 2 ≤ N := by
      show 2 ≤ 2^(j+1)
      rw [pow_succ]
      have hp : 0 < 2^j := by positivity
      omega
    have hr' := hr N hN
    change (∑ i ∈ s, trunc3 N (d i)) ≤ _ at ih
    linarith

/-- Conditional on the rich-line estimate (not a formalization of Szemeredi--Trotter). -/
theorem cubic_moment (s : Finset ι) (d : ι → ℕ) (D j : ℕ)
    (hr : ∀ t : ℕ, 2 ≤ t → (s.filter (fun i => t ≤ d i)).card * t^3 ≤ D)
    (hm : ∀ i ∈ s, d i < 2^(j+1)) :
    (∑ i ∈ s, d i ^ 3) ≤ s.card + 8*j*D := by
  calc
    _ = ∑ i ∈ s, trunc3 (2^(j+1)) (d i) := by
      apply sum_congr rfl
      intro i hi
      exact (ite_eq_left (hm i hi) : trunc3 (2^(j+1)) (d i) = d i ^ 3).symm
    _ ≤ _ := moment_aux s d D hr j
end

#print axioms lift_injective
#print axioms on_anchor
#print axioms on_displacement
#print axioms crossed_geometry
#print axioms possibleLines_card
#print axioms slice_card
#print axioms count_crossed
#print axioms move_mul_left
#print axioms move_mul_right
#print axioms amgm2
#print axioms amgm3
#print axioms expand3
#print axioms holder3

#print axioms dyadic_step
#print axioms moment_aux
#print axioms cubic_moment
end AMI.Rebuild
