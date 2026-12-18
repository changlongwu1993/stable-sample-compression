import StableCompression.Bounds
import StableCompression.Proper
import StableCompression.Pure
import StableCompression.Teaching

/-! The separation theorem and the connection with encoder/decoder formulations. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable
variable {M N k d b : ℕ}

def OneWithBits (M N b : ℕ) : Prop :=
  ∃ dec : (Fin b → Bool) → Sample (Grid M N) → Grid M N → Prop,
    (∀ w K, ∃ j, ∃ t ≤ N, dec w K = threshold j t) ∧
    ∀ S : Sample (Grid M N), Sep S →
      ∃ w, ∃ K ⊆ S, K.card ≤ 1 ∧ Fits S (dec w K)

/-- In particular one can take b to be the smallest integer with M ≤ 2^b. -/
theorem one_with_bits (hm : 0 < M) (hb : M ≤ 2^b) (N : ℕ) : OneWithBits M N b := by
  haveI : Nonempty (Fin M) := ⟨⟨0,hm⟩⟩
  have hc : Fintype.card (Fin M) ≤ Fintype.card (Fin b → Bool) := by
    simpa [Fintype.card_fun] using hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨dec,hd,h⟩ := proper_one M N
  refine ⟨fun w => dec (Function.invFun e w),fun w K =>
    ⟨_,hd _ K⟩,fun S hs => ?_⟩
  obtain ⟨j,K,hK,hl,hf⟩ := h S hs
  exact ⟨e j,K,hK,hl,by dsimp only; rw [Function.leftInverse_invFun e.injective j]; exact hf⟩

/-- msg may have arbitrary size. Stability is equality of functions on the
entire grid, with no condition on the intermediate retained sets or messages. -/
def Scheme (M N k : ℕ) (msg : Type) : Prop :=
  ∃ (keep : Sample (Grid M N) → Sample (Grid M N)) (note : Sample (Grid M N) → msg)
    (dec : Sample (Grid M N) → msg → Grid M N → Prop),
    ∀ S, (∃ j, ∃ t ≤ N, Fits S (threshold j t)) →
      keep S ⊆ S ∧ (keep S).card ≤ k ∧ Fits S (dec (keep S) (note S)) ∧
      ∀ U, keep S ⊆ U → U ⊆ S → dec (keep U) (note U) = dec (keep S) (note S)

theorem scheme_good {msg : Type} (h : Scheme M N k msg) : ∃ g : Rule (Grid M N), Good k g := by
  obtain ⟨keep,note,dec,h⟩ := h
  refine ⟨fun S => dec (keep S) (note S),fun S hs => ?_⟩
  obtain ⟨hk,hc,hf,ht⟩ := h S ((sep_iff S).mp hs)
  exact ⟨hf,keep S,hk,hc,ht⟩

theorem good_scheme {g : Rule (Grid M N)} (hg : Good k g) : Scheme M N k Unit := by
  have ex (S : Sample (Grid M N)) : ∃ K ⊆ S, K.card ≤ k ∧ (Sep S → Supports g S K) := by
    by_cases hs : Sep S
    · obtain ⟨_,K,hK,hc,hf⟩ := hg S hs
      exact ⟨K,hK,hc,fun _ => hf⟩
    · exact ⟨∅,empty_subset _,by simp,by simp [hs]⟩
  choose K hk hc h using ex
  have same (S : Sample (Grid M N)) (hs : Sep S) : g (K S) = g S :=
    h S hs _ (Subset.refl _) (hk S)
  refine ⟨K,fun _ => (),fun U _ => g U,fun S hS => ?_⟩
  have hs := (sep_iff S).mpr hS
  refine ⟨hk S,hc S,by dsimp only; rw [same S hs]; exact (hg _ hs).1,fun U h₁ h₂ => ?_⟩
  have hu : Sep U := by
    obtain ⟨j,hj⟩ := hs
    exact ⟨j,fun a ha b hb => hj a (h₂ ha) b (h₂ hb)⟩
  dsimp only
  rw [same _ hu,same _ hs,h S hs U h₁ h₂]

/-- Explicit encoder/decoder form of the lower bound with arbitrary side information. -/
theorem grid_no_scheme (hM : 2*k*k+k < M) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ msg : Type, ¬ Scheme M N k msg := by
  obtain ⟨N₀,h⟩ := grid_lower hM
  refine ⟨N₀,fun N hN msg hs => ?_⟩
  obtain ⟨g,hg⟩ := scheme_good hs
  exact h N hN g hg

/-- Main theorem. All inequalities are finite and exact. The predicate
StableBound includes the explicit inequality 4^d ≤ 144*d*k^4. -/
theorem separation_at (d : ℕ) (hd : 1 ≤ d) (hN : commonCutoff d ≤ N) :
      VCExact (middle d) N d ∧
      StableBound d N ∧
      (∀ k, ∀ msg : Type, Scheme (middle d) N k msg →
        middle d ≤ 2*k*k+k ∧ middle d ≤ 3*k^2 ∧ 4^d ≤ 144*d*k^4) ∧
      Pure (middle d) N (80*(d+1)) ∧
      (∀ k, Pure (middle d) N k → d ≤ k) ∧
      (∀ b, middle d ≤ 2^b → OneWithBits (middle d) N b) ∧
      Recursive (middle d) N 1 ∧ Nonclashing (middle d) N 1 ∧
      ¬ Recursive (middle d) N 0 ∧ ¬ Nonclashing (middle d) N 0 ∧
      ProperStable (middle d) N (2*middle d-1) ∧
      (∀ k, ProperStable (middle d) N k → middle d ≤ 2*k+1) := by
  obtain ⟨hv,hb⟩ := stable_exponential_at hd hN
  unfold commonCutoff at hN
  have hm := middle_pos d
  obtain ⟨r,n,r0,n0⟩ := teaching_one hm (show 0 < N by omega)
  refine ⟨hv,hb,?_,pure_upper hv hm (middle_upper d),fun k => pure_lower hv.1,
    fun b h => one_with_bits hm h N,r,n,r0,n0,Proper.upper _ _,fun k => Proper.lower hm (by omega)⟩
  intro k msg hs
  obtain ⟨g,hg⟩ := scheme_good hs
  exact hb _ _ hg

theorem separation (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      VCExact (middle d) N d ∧
      StableBound d N ∧
      (∀ k, ∀ msg : Type, Scheme (middle d) N k msg →
        middle d ≤ 2*k*k+k ∧ middle d ≤ 3*k^2 ∧ 4^d ≤ 144*d*k^4) ∧
      Pure (middle d) N (80*(d+1)) ∧
      (∀ k, Pure (middle d) N k → d ≤ k) ∧
      (∀ b, middle d ≤ 2^b → OneWithBits (middle d) N b) ∧
      Recursive (middle d) N 1 ∧ Nonclashing (middle d) N 1 ∧
      ¬ Recursive (middle d) N 0 ∧ ¬ Nonclashing (middle d) N 0 ∧
      ProperStable (middle d) N (2*middle d-1) ∧
      (∀ k, ProperStable (middle d) N k → middle d ≤ 2*k+1) :=
  ⟨commonCutoff d,fun _ hN => separation_at d hd hN⟩
end Stable
