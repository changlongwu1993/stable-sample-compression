import StableCompression.Lower
import StableCompression.Dimension

/-! Finite inequalities for the exponential lower bound. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable
variable {M N k d : ℕ}

lemma middle_pos (d : ℕ) : 0 < middle d := Nat.choose_pos (by omega)

lemma middle_upper (d : ℕ) : middle d ≤ 2^d := by
  have h : (univ : Sub d).powersetCard (d/2) ⊆ (univ : Sub d).powerset :=
    fun _ ha => mem_powerset.mpr (mem_powersetCard.mp ha).1
  have h := card_le_card h
  simpa [card_powersetCard,card_powerset,middle] using h

lemma even_est (n : ℕ) (hn : 1 ≤ n) : 4^(2*n) ≤ 4*n*n.centralBinom^2 := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    apply Nat.le_of_mul_le_mul_left (c := n+1) _ (by omega)
    calc
      (n+1)*4^(2*(n+1)) = (n+1)*16*4^(2*n) := by rw [Nat.mul_add,pow_add]; ring
      _ ≤ (n+1)*16*(4*n*n.centralBinom^2) := Nat.mul_le_mul_left _ ih
      _ ≤ 4*(2*(2*n+1)*n.centralBinom)^2 := by
        have h : 0 ≤ n.centralBinom^2 := Nat.zero_le _
        nlinarith only [h]
      _ = (n+1)*(4*(n+1)*(n+1).centralBinom^2) := by
        rw [← Nat.succ_mul_centralBinom_succ]; ring

lemma middle_est (hd : 1 ≤ d) : 4^d ≤ 16*d*(middle d)^2 := by
  by_cases h : d = 1
  · subst d; decide
  let n := d/2
  have hn : 1 ≤ n := by omega
  have h1 : n.centralBinom ≤ middle d :=
    Nat.choose_le_choose n (by omega : 2*n ≤ d)
  calc
    4^d ≤ 4^(2*n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4*4^(2*n) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ 4*(4*n*n.centralBinom^2) := Nat.mul_le_mul_left _ (even_est n hn)
    _ = 16*n*n.centralBinom^2 := by ring
    _ ≤ 16*d*middle d^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h1 2)

lemma good_mono {g : Rule (Grid M N)} {l : ℕ} (h : k ≤ l) (hg : Good k g) : Good l g := by
  intro S hs
  obtain ⟨fit,K,hsub,hk,hst⟩ := hg S hs
  exact ⟨fit,K,hsub,hk.trans h,hst⟩

theorem grid_uniform (hM : 1 ≤ M) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k, ∀ g : Rule (Grid M N), Good k g → M ≤ 2*k*k+k := by
  let bad := (range M).filter fun l => 2*l*l+l < M
  have hne : bad.Nonempty := ⟨0,by simp [bad,show 0 < M from hM]⟩
  obtain ⟨N₀,h⟩ := grid_lower (mem_filter.mp (bad.max'_mem hne)).2
  refine ⟨N₀,fun N hN k g hg => ?_⟩
  by_contra! hk
  have hk' : k ∈ bad := mem_filter.mpr ⟨mem_range.mpr (by omega),hk⟩
  exact h N hN g (good_mono (le_max' bad _ hk') hg)

def StableBound (d N : ℕ) : Prop :=
  ∀ k, ∀ g : Rule (Grid (middle d) N), Good k g →
    middle d ≤ 2*k*k+k ∧ middle d ≤ 3*k^2 ∧ 4^d ≤ 144*d*k^4

/-- All sufficiently large finite grids of the indicated width have dimension
exactly d, and even improper reconstruction-stable rules obey the given bounds. -/
theorem stable_exponential (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, VCExact (middle d) N d ∧ StableBound d N := by
  obtain ⟨B,hB⟩ := grid_uniform (middle_pos d)
  refine ⟨B+d+1,fun N hN => ⟨exact_dimension hd (by omega),?_⟩⟩
  intro k g hg
  have h₁ := hB N (by omega) k g hg
  have h₂ : middle d ≤ 3*k^2 := by nlinarith [Nat.le_mul_self k]
  refine ⟨h₁,h₂, (middle_est hd).trans ?_⟩
  calc
    16*d*middle d^2 ≤ 16*d*(3*k^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 2)
    _ = 144*d*k^4 := by ring
end Stable
