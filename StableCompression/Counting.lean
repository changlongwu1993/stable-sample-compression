import StableCompression.Local
import Mathlib.Tactic.ByContra

/-! Bounded integer perturbations. For a mask on each retained row,
we can move any specified coordinate outside at most k exceptions, with
zero net change to every masked sum. This is an elementary substitute
for a rational nullspace construction. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable

def width (M k : ℕ) := (M+1)^k + 1
def span (M k : ℕ) := k*M*(3*width M k+1)+1
def budget (M k : ℕ) : ℤ := (M:ℤ)*span M k + 4*width M k + 10

variable {M k : ℕ} {α : Type}

lemma width_pos (M k : ℕ) : 0 < (width M k : ℤ) := by
  unfold width
  positivity

lemma budget_large (M k : ℕ) :
    (span M k : ℤ) + 2*width M k < budget M k := by
  unfold budget
  by_cases h : M = 0
  · subst M
    simp [span]
    omega
  have b : (1 : ℤ) ≤ (M : ℤ) := by omega
  have := mul_le_mul_of_nonneg_right b (show (0:ℤ) ≤ span M k by positivity)
  omega

/-- A common empty band in the retained rows. -/
lemma empty_band (R : Finset α) (hc : R.card ≤ k) (a : α → Loc M) :
    ∃ t : ℤ, 1 ≤ t ∧ t ≤ span M k ∧
      ∀ r ∈ R, ∀ j, a r j < t ∨ t + 3*width M k < a r j := by
  let I := (R ×ˢ (univ : Finset (Fin M))) ×ˢ range (3*width M k+1)
  let bad := I.image fun p => (a p.1.1 p.1.2 - (p.2 : ℤ) - 1).toNat
  have hcard : bad.card < (range (span M k)).card := by
    apply lt_of_le_of_lt card_image_le
    simp only [I,card_product,card_univ,Fintype.card_fin,card_range,span]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
  obtain ⟨x,hx,hb⟩ := exists_mem_not_mem_of_card_lt_card hcard
  rw [mem_range] at hx
  refine ⟨(x:ℤ)+1, by omega, by omega, ?_⟩
  intro r hr j
  by_contra! h
  apply hb
  refine mem_image.mpr ⟨((r,j),(a r j - (x+1:ℤ)).toNat),
    mem_product.mpr ⟨mem_product.mpr ⟨hr,mem_univ _⟩,mem_range.mpr ?_⟩, ?_⟩
  · omega
  · dsimp; omega

def Move (R : Finset α) (mask : α → Finset (Fin M)) (H : ℕ) (j : Fin M) : Prop :=
  ∃ v : Loc M, 0 < v j ∧ (∀ i, -(H : ℤ) ≤ v i ∧ v i ≤ H) ∧
    ∀ r ∈ R, ∑ i ∈ mask r, v i = 0

lemma flexible (R : Finset α) (hc : R.card ≤ k) (mask : α → Finset (Fin M)) :
    ∃ B : Finset (Fin M), B.card ≤ k ∧ ∀ j ∉ B, Move R mask (width M k) j := by
  let H := width M k
  let B := univ.filter (fun j => ¬Move R mask H j)
  refine ⟨B, ?_, fun j hj => by
    by_contra h
    exact hj (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  let V := ↥B → Fin H
  let fill (x : V) (j : Fin M) : ℕ := if hj : j ∈ B then (x ⟨j,hj⟩).val else 0
  have hp : 0 < H := Nat.succ_pos _
  have bound (x : V) (j : Fin M) : fill x j < H := by
    unfold fill
    split
    · exact Fin.isLt _
    · exact hp
  let code (x : V) (r : ↥R) : Fin ((M+1)*H) :=
    ⟨∑ i ∈ mask r.val, fill x i, by
      have b := sum_le_card_nsmul (mask r.val) (fill x) H (fun i _ => (bound x i).le)
      change (∑ i ∈ mask r.val, fill x i) ≤ (mask r.val).card * H at b
      have ht : (mask r.val).card ≤ M := by simpa using card_le_univ (mask r.val)
      rw [Nat.succ_mul]
      exact lt_of_le_of_lt (b.trans (Nat.mul_le_mul_right H ht)) (by omega)⟩
  have hinj : Function.Injective code := by
    have dir (x y : V) (he : code x = code y) (j : ↥B) : (x j).val ≤ (y j).val := by
      apply le_of_not_gt
      intro h
      apply (mem_filter.mp j.property).2
      refine ⟨fun i => (fill x i : ℤ) - fill y i, ?_, ?_, ?_⟩
      · simpa [fill,j.property] using (show (0:ℤ) < (x j).val - (y j).val by omega)
      · intro i
        dsimp only
        have := bound x i
        have := bound y i
        omega
      · intro r hr
        have heq : ∑ i ∈ mask r, fill x i = ∑ i ∈ mask r, fill y i :=
          congrArg Fin.val (congrFun he ⟨r,hr⟩)
        rw [sum_sub_distrib, sub_eq_zero]
        exact_mod_cast heq
    intro x y he
    funext j
    exact Fin.ext (le_antisymm (dir x y he j) (dir y x he.symm j))
  have c := Fintype.card_le_of_injective code hinj
  simp only [V,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at c
  apply le_of_not_gt
  intro hx
  have lb : H^(k+1) ≤ H^B.card := Nat.pow_le_pow_right hp hx
  have ub := Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos M) hp) hc
  have bad := lb.trans (c.trans ub)
  rw [Nat.mul_pow, Nat.pow_succ, Nat.mul_comm (H^k)] at bad
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right
    (show (M+1)^k < H from Nat.lt_succ_self _) (Nat.pow_pos hp))) bad

end Stable

