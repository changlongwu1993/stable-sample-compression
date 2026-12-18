import StableCompression.Basic
import Mathlib.Data.Fintype.Sum

/-! A finite counting argument for simultaneous transmission of a coordinate.
Each test supplies exponentially many distinct keys to one shared table.
We count the tables that miss a color by restricting to a set and its complement. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable
namespace Coding
variable {M e q d : ℕ}

lemma twice (hm : 0 < M) : 2*(M-1)^M ≤ M^M := by
  cases M with
  | zero => omega
  | succ a =>
    simp only [Nat.succ_sub_one]
    by_cases ha : a = 0
    · subst a; decide
    have aux (n : ℕ) : (a+n)*a^n ≤ a*(a+1)^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          (a+(n+1))*a^(n+1) ≤ (a+n)*a^n*(a+1) := by
            rw [pow_succ]; nlinarith only [Nat.zero_le (n*a^n)]
          _ ≤ a*(a+1)^n*(a+1) := Nat.mul_le_mul_right _ ih
          _ = a*(a+1)^(n+1) := by rw [pow_succ,mul_assoc]
    apply Nat.le_of_mul_le_mul_left (c := a) _ (by omega)
    apply le_trans _ (aux (a+1))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

lemma miss_factor {r : ℕ} (hm : 0 < M) (hr : M*e ≤ r) :
    2^e*(M-1)^r ≤ M^r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add,pow_add M,pow_mul,pow_mul M,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (twice hm) e)
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

variable {K A : Type} [Fintype K] [Fintype A]

def miss (T : Finset K) (j : Fin M) : Finset (K → Fin M) :=
  univ.filter fun f => ∀ x ∈ T, f x ≠ j

lemma miss_count (T : Finset K) (j : Fin M) (hr : M*e ≤ T.card) :
    2^e*(miss T j).card ≤ Fintype.card (K → Fin M) := by
  let res : ↥(miss T j) → (↥T → {i : Fin M // i ≠ j}) × (↥(Tᶜ) → Fin M) :=
    fun f => (fun x => ⟨f.val x.val,(mem_filter.mp f.property).2 x x.property⟩,fun x => f.val x.val)
  have hi : Function.Injective res := by
    intro f g he
    apply Subtype.ext
    funext x
    by_cases h : x ∈ T
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst he) ⟨x,h⟩)
    · exact congrFun (congrArg Prod.snd he) ⟨x,mem_compl.mpr h⟩
  have hc : Fintype.card {i : Fin M // i ≠ j} = M-1 := by
    simp
  have hb := Fintype.card_le_of_injective res hi
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    hc,Fintype.card_coe,Fintype.card_coe,Fintype.card_fin] at hb
  refine (Nat.mul_le_mul_left (2^e) hb).trans ?_
  rw [← mul_assoc,Fintype.card_fun,Fintype.card_fin,← card_add_card_compl T,pow_add M]
  exact Nat.mul_le_mul_right _ (miss_factor (by have := j.isLt; omega) hr)

lemma table_exists (keys : A → (Fin q → Bool) → K) (hm : 0 < M)
    (hr : M*e ≤ 2^q) (hc : Fintype.card A * M < 2^e) :
    ∃ f : K → Fin M, ∀ a, Function.Injective (keys a) → ∀ j, ∃ w, f (keys a w) = j := by
  let bad (p : A × Fin M) :=
    if Function.Injective (keys p.1) then miss (univ.image (keys p.1)) p.2 else ∅
  let n := Fintype.card (K → Fin M)
  have hn : 0 < n := by simp only [n,Fintype.card_fun,Fintype.card_fin]; positivity
  have bound (p : A × Fin M) : 2^e*(bad p).card ≤ n := by
    unfold bad
    split
    next h =>
      apply miss_count
      simpa [card_image_of_injective _ h,Fintype.card_fun] using hr
    next => simp
  by_contra! h
  have cover : (univ : Finset (K → Fin M)) ⊆ univ.biUnion bad := by
    intro f _
    obtain ⟨a,hi,j,hj⟩ := h f
    refine mem_biUnion.mpr ⟨(a,j),mem_univ _,?_⟩
    simp only [bad,if_pos hi,miss,mem_filter,mem_univ,true_and]
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact hj w
  have abs : 2^e*n < 2^e*n := by
    calc
      2^e*n ≤ 2^e*(∑ p, (bad p).card) := by
        apply Nat.mul_le_mul_left
        simpa only [card_univ,n] using (card_le_card cover).trans card_biUnion_le
      _ = ∑ p, 2^e*(bad p).card := mul_sum _ _ _
      _ ≤ ∑ _p : A × Fin M, n := sum_le_sum fun p _ => bound p
      _ = Fintype.card A*M*n := by simp
      _ < 2^e*n := Nat.mul_lt_mul_of_pos_right hc hn
  exact lt_irrefl _ abs

abbrev Key (q M : ℕ) := Fin q → Fin M → Bool
abbrev Pairs (q M : ℕ) := Fin q → Bool → Fin M → Bool

def keys (a : Pairs q M) (w : Fin q → Bool) : Key q M := fun i => a i (w i)

def slots (d : ℕ) := 18*(d+1)

theorem coordinate_table (hm : 0 < M) (hm' : M ≤ 2^d) :
    ∃ f : Key (slots d) M → Fin M, ∀ a, Function.Injective (keys a) →
      ∀ j, ∃ w, f (keys a w) = j := by
  let q := slots d
  let e := M*2*q+d+1
  apply table_exists _ hm (e := e)
  · calc
      M*e ≤ 2^d*(2^d*(37*(d+1))) := by
        apply Nat.mul_le_mul hm'
        have he : (d+1) ≤ 2^d*(d+1) := Nat.le_mul_of_pos_left _ (by positivity)
        have h₁ := Nat.mul_le_mul_right (2*q) hm'
        unfold e
        unfold q slots at *
        nlinarith only [he,h₁]
      _ ≤ 2^d*(2^d*(2^6*2^d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide) Nat.lt_two_pow_self))
      _ = 2^(d+(d+(6+d))) := by simp only [pow_add]
      _ ≤ 2^(slots d) := Nat.pow_le_pow_right (by decide) (by unfold slots; omega)
  · simp only [Pairs,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul]
    calc
      2^(M*2*slots d)*M ≤ 2^(M*2*q)*2^d := Nat.mul_le_mul_left _ hm'
      _ = 2^(M*2*q+d) := (pow_add _ _ _).symm
      _ < 2^e := by unfold e; rw [pow_succ]; have : 0 < 2^(M*2*q+d) := by positivity
                    omega
end Coding
end Stable
