import StableCompression.Rows
import StableCompression.Schemes

/-! The auxiliary sharp-order bound for proper stable reconstruction. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable
variable {M N k : ℕ}

def ProperStable (M N k : ℕ) : Prop :=
  ∃ g : Rule (Grid M N), Good k g ∧
    ∀ S, Sep S → ∃ j, ∃ t ≤ N, g S = threshold j t

namespace Proper
def separates (S : Sample (Grid M N)) (j : Fin M) :=
  ∀ a ∈ S, ∀ b ∈ S, a.2 = false → b.2 = true → a.1 j < b.1 j

def goodCols (S : Sample (Grid M N)) := univ.filter (separates S)

lemma cols {S : Sample (Grid M N)} {i : Fin M} :
    i ∈ goodCols S ↔ separates S i := by simp [goodCols]

lemma nonempty {S : Sample (Grid M N)} (hs : Sep S) : (goodCols S).Nonempty :=
  ⟨hs.choose,cols.mpr hs.choose_spec⟩

def first {S : Sample (Grid M N)} (hs : Sep S) := (goodCols S).min' (nonempty hs)

def level (i : Fin M) (a : Grid M N × Bool) := if a.2 = false then (a.1 i).val+1 else 0

def rule (S : Sample (Grid M N)) : Grid M N → Prop :=
  if h : Sep S then threshold (first h) (S.sup (level (first h))) else fun _ => False

lemma first_sep {S : Sample (Grid M N)} (hs : Sep S) : separates S (first hs) :=
  cols.mp (min'_mem _ _)

lemma sup_one {X : Type} (v : X → ℕ) (S : Finset X) :
    ∃ C ⊆ S, C.card ≤ 1 ∧ S.sup v ≤ C.sup v := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact ⟨∅,Subset.refl _,by simp,le_rfl⟩
  obtain ⟨a,ha,h⟩ := S.exists_max_image v hne
  exact ⟨{a},singleton_subset_iff.mpr ha,by simp,by rw [sup_singleton]; exact Finset.sup_le h⟩

lemma blockers {S : Sample (Grid M N)} (hs : Sep S) :
    ∃ B ⊆ S, B.card ≤ (M-1)*2 ∧
      ∀ U, B ⊆ U → ∀ j, separates U j → first hs ≤ j := by
  let i := first hs
  have ex (j : Fin M) :
      ∃ R ⊆ S, R.card ≤ 2 ∧ (j < i → ∀ U, R ⊆ U → ¬ separates U j) := by
    by_cases hj : j < i
    · have bad : ¬ separates S j := fun h => not_le.mpr hj (min'_le _ j (cols.mpr h))
      unfold separates at bad
      push_neg at bad
      obtain ⟨a,ha,b,hb,h₁,h₂,h₃⟩ := bad
      exact ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),
        by have := card_insert_le a {b}; simpa using this,
        fun _ _ hU h => not_lt.mpr h₃ (h a (hU (by simp)) b (hU (by simp)) h₁ h₂)⟩
    · exact ⟨∅,empty_subset _,by simp,fun h => (hj h).elim⟩
  choose R hr hc hb using ex
  refine ⟨(univ.erase i).biUnion R,biUnion_subset.mpr (fun j _ => hr j),?_,?_⟩
  · apply card_biUnion_le.trans
    exact (sum_le_sum (s := univ.erase i) (fun j _ => hc j)).trans (by
      simp [card_erase_of_mem (mem_univ i)])
  · intro U hu j hj
    by_contra! h
    exact hb j h U (Subset.trans (subset_biUnion_of_mem R (mem_erase.mpr ⟨h.ne,mem_univ _⟩)) hu) hj

theorem upper (M N : ℕ) : ProperStable M N (2*M-1) := by
  refine ⟨rule,fun S hs => ?_,fun S hs => ?_⟩
  · let i := first hs
    have hi : separates S i := first_sep hs
    obtain ⟨B,hB,hc,hb⟩ := blockers hs
    obtain ⟨C,hC,hC',hmax⟩ := sup_one (level i) S
    refine ⟨?_,B ∪ C,union_subset hB hC,?_,?_⟩
    · rw [rule,dif_pos hs]
      intro a ha
      change S.sup (level i) ≤ (a.1 i).val ↔ a.2 = true
      constructor
      · intro h
        have hh := (Finset.le_sup (f := level i) ha).trans h
        cases e : a.2
        · simp [level,e] at hh
        · rfl
      · intro h
        apply Finset.sup_le
        intro b hb'
        by_cases hn : b.2 = false
        · rw [level,if_pos hn]
          exact hi b hb' a ha hn h
        · simp [level,hn]
    · have hm := i.isLt
      have := card_union_le B C
      omega
    · intro U h₁ h₂
      have hi' : separates U i := fun a ha b h' => hi a (h₂ ha) b (h₂ h')
      have hu : Sep U := ⟨i,hi'⟩
      have he : first hu = i := le_antisymm (min'_le _ _ (cols.mpr hi'))
        (hb U (Subset.trans subset_union_left h₁) _ (first_sep hu))
      have hv : U.sup (level i) = S.sup (level i) := le_antisymm (sup_mono h₂)
        (hmax.trans (sup_mono (Subset.trans subset_union_right h₁)))
      rw [rule,dif_pos hu,rule,dif_pos hs,he,hv]
  · rw [rule,dif_pos hs]
    refine ⟨_,_,Finset.sup_le ?_,rfl⟩
    intro a _
    unfold level
    split
    · exact (a.1 _).isLt
    · exact Nat.zero_le _

theorem lower (hm : 0 < M) (hn : 2 ≤ N) (hp : ProperStable M N k) : M ≤ 2*k+1 := by
  obtain ⟨g,hg,hp⟩ := hp
  let p : Grid M N := fun _ => ⟨1,hn⟩
  let q (j : Fin M) : Grid M N := fun l =>
    if l = j then ⟨1,hn⟩ else ⟨0,by omega⟩
  let neg (j : Fin M) := (q j,false)
  let S (i : Fin M) := insert (p,true) ((univ.erase i).image neg)
  have mem (i j : Fin M) (hne : j ≠ i) : neg j ∈ S i :=
    mem_insert_of_mem (mem_image_of_mem neg (mem_erase.mpr ⟨hne,mem_univ _⟩))
  have hs (i : Fin M) : Sep (S i) := by
    apply (sep_iff _).mpr
    refine ⟨i,1,by omega,fun a ha => ?_⟩
    rcases mem_insert.mp ha with rfl|ha
    · simp [threshold,p]
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      simp [threshold,neg,q,(mem_erase.mp hj).1.symm]
  have pos (i : Fin M) : g (S i) (q i) := by
    obtain ⟨j,t,_,he⟩ := hp _ (hs i)
    have fit := (hg _ (hs i)).1
    rw [he] at fit ⊢
    have ht : t ≤ 1 := (fit (p,true) (mem_insert_self _ _)).mpr rfl
    by_cases e : j = i
    · simpa [threshold,q,e] using ht
    · have hf := fit (neg j) (mem i j e)
      simp [threshold,q,neg,ht] at hf
  have ks (i : Fin M) : ∃ K ⊆ S i, K.card ≤ k ∧ Supports g (S i) K :=
    (hg _ (hs i)).2
  choose K hK hc hst using ks
  let E (i : Fin M) := univ.filter (fun j => neg j ∈ K i)
  have inj : Function.Injective neg := by
    intro i j he
    by_contra h
    have he' : q i i = q j i := congrFun (congrArg Prod.fst he) i
    simp [q,h] at he'
  have hd (i : Fin M) : (E i).card ≤ k :=
    (card_le_card_of_injOn neg (fun _ h => (mem_filter.mp h).2) inj.injOn).trans (hc i)
  have cross (i j : Fin M) (h : j ∉ E i) : K i ⊆ S j := by
    intro a ha
    rcases mem_insert.mp (hK i ha) with rfl|h'
    · exact mem_insert_self _ _
    obtain ⟨l,_,rfl⟩ := mem_image.mp h'
    exact mem j l (by rintro rfl; exact h (mem_filter.mpr ⟨mem_univ _,ha⟩))
  obtain ⟨i,hi⟩ := low_degree hm E hd
  by_contra! h
  have small : (insert i (E i ∪ univ.filter fun j => i ∈ E j)).card <
      (univ : Finset (Fin M)).card := by
    have h₁ := (card_union_le (E i) _).trans (Nat.add_le_add (hd i) hi)
    exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right h₁ 1).trans_lt (by simp; omega))
  obtain ⟨j,_,hj⟩ := exists_mem_not_mem_of_card_lt_card small
  simp only [mem_insert,mem_union,mem_filter,mem_univ,true_and,not_or] at hj
  have hi' := hst i _ subset_union_left (union_subset (hK i) (cross j i hj.2.2))
  have hj' := hst j _ subset_union_right (union_subset (cross i j hj.2.1) (hK j))
  have hv := pos i
  rw [← hi',hj'] at hv
  exact Bool.false_ne_true (((hg _ (hs j)).1 _ (mem j i (Ne.symm hj.1))).mp hv)

end Proper
end Stable
