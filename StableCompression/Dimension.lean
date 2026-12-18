import StableCompression.Basic
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
open Finset Function
open scoped Classical

/-! The middle layer is the exact feature count needed for shattering.
We use Hall and Sperner to cover the Boolean lattice by chains. -/
noncomputable section
namespace Stable

def middle (d : ℕ) := d.choose (d/2)

variable {d M N : ℕ}

abbrev Sub (d : ℕ) := Finset (Fin d)
abbrev Node (d : ℕ) := Sub d ⊕ Fin (middle d)

def prev (S : Sub d) : Finset (Node d) :=
  (univ.filter fun T => T ⊂ S).disjSum univ

/-- Match each set to a smaller predecessor or to a chain start. -/
lemma match_prev (d : ℕ) :
    ∃ f : Sub d → Node d, Injective f ∧ ∀ S, f S ∈ prev S := by
  apply (all_card_le_biUnion_card_iff_existsInjective' prev).mp
  intro A
  rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simp
  let P (S : Sub d) := ∃ T ∈ A, S ⊂ T
  have ant : IsAntichain (· ⊆ ·) (↑(A.filter (fun S => ¬ P S)) : Set (Sub d)) := by
    intro S hs T ht hne hst
    exact (mem_filter.mp hs).2 ⟨T,(mem_filter.mp ht).1,
      Finset.ssubset_iff_subset_ne.mpr ⟨hst,hne⟩⟩
  have hcard : (A.filter fun S => ¬P S).card ≤ middle d := by
    simpa only [Fintype.card_fin,middle] using ant.sperner
  have sub : (A.filter P).disjSum (univ : Finset (Fin (middle d))) ⊆ A.biUnion prev := by
    rintro (S|j) h
    · obtain ⟨T,hT,hST⟩ := (mem_filter.mp (inl_mem_disjSum.mp h)).2
      exact mem_biUnion.mpr ⟨T,hT,inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,hST⟩)⟩
    · exact mem_biUnion.mpr ⟨a,ha,inr_mem_disjSum.mpr (mem_univ _)⟩
  refine le_trans ?_ (card_le_card sub)
  rw [card_disjSum,card_univ,Fintype.card_fin]
  have := filter_card_add_filter_neg_card_eq_card (s := A) P
  omega

def contents : Node d → Sub d
  | .inl S => S
  | .inr _ => ∅

lemma chain_cover (d : ℕ) :
    ∃ c : Sub d → Fin (middle d), ∀ S T, c S = c T → S ⊆ T ∨ T ⊆ S := by
  obtain ⟨f,hf,hm⟩ := match_prev d
  let nextNode (x : Node d) : Node d :=
    if h : ∃ S, f S = x then .inl h.choose else x
  have inv (S : Sub d) : nextNode (f S) = .inl S := by
    have h : ∃ T, f T = f S := ⟨S,rfl⟩
    simp only [nextNode,dif_pos h,hf h.choose_spec]
  have grow (x : Node d) : contents x ⊆ contents (nextNode x) := by
    by_cases h : ∃ S, f S = x
    · obtain ⟨S,rfl⟩ := h
      rw [inv]
      have hx := hm S
      cases e : f S with
      | inl T =>
        rw [e] at hx
        exact (mem_filter.mp (inl_mem_disjSum.mp hx)).2.1
      | inr j => exact empty_subset _
    · simp [nextNode,h]
  have reach (S : Sub d) :
      ∃ j : Fin (middle d), ∃ n : ℕ, nextNode^[n] (.inr j) = .inl S := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      have p := hm S
      cases e : f S with
      | inr j => exact ⟨j,1,by rw [← e]; exact inv S⟩
      | inl T =>
        rw [e] at p
        obtain ⟨j,n,hn⟩ := ih T (mem_filter.mp (inl_mem_disjSum.mp p)).2
        exact ⟨j,n+1, by rw [iterate_succ_apply',hn,← e,inv]⟩
  choose c n hc using reach
  have mono (j : Fin (middle d)) :
      Monotone (fun i : ℕ => contents (nextNode^[i] (.inr j))) := by
    apply monotone_nat_of_le_succ
    intro m
    simp only [iterate_succ_apply']
    exact grow _
  refine ⟨c,fun S T h => ?_⟩
  have hS := hc S
  rw [h] at hS
  rcases le_total (n S) (n T) with e|e
  · left; simpa only [hS,hc T,contents] using (mono (c T) e)
  · right; simpa only [hS,hc T,contents] using (mono (c T) e)

/-- A grid classifier uses coordinate j and a natural cut t. Taking
t=0 or t=N allows the two constant classifiers on the zero-based grid. -/
def threshold (j : Fin M) (t : ℕ) (x : Grid M N) : Prop := t ≤ (x j).val

def Shatters (M N d : ℕ) : Prop :=
  ∃ x : Fin d → Grid M N, ∀ S : Sub d, ∃ j : Fin M, ∃ t ≤ N,
    ∀ p : Fin d, threshold j t (x p) ↔ p ∈ S

def VCExact (M N d : ℕ) : Prop := Shatters M N d ∧ ∀ s, Shatters M N s → s ≤ d

lemma middle_shatters (hM : middle d ≤ M) (hN : d ≤ N) : Shatters M N d := by
  obtain ⟨c₀,hc₀⟩ := chain_cover d
  let c (S : Sub d) : Fin M := ⟨(c₀ S).val, (c₀ S).isLt.trans_le hM⟩
  have hc (T S : Sub d) (h : c T = c S) := hc₀ T S (Fin.ext (congrArg (@Fin.val M) h))
  let fibre (j : Fin M) (p : Fin d) := univ.filter fun S : Sub d => c S = j ∧ p ∈ S
  let earlier (j : Fin M) (p : Fin d) :=
    univ.filter fun q => (fibre j q).card < (fibre j p).card
  have bound (j : Fin M) (p : Fin d) : (earlier j p).card < N := by
    have h : earlier j p ⊂ univ := ⟨subset_univ _,fun le =>
      lt_irrefl _ (mem_filter.mp (le (mem_univ p))).2⟩
    have ht := card_lt_card h
    rw [card_univ,Fintype.card_fin] at ht
    exact ht.trans_le hN
  let x (p : Fin d) (j : Fin M) : Fin N := ⟨(earlier j p).card,bound j p⟩
  refine ⟨x,fun S => ?_⟩
  have sep (p : Fin d) (hp : p ∈ S) (q : Fin d) (hq : q ∉ S) :
      (fibre (c S) q).card < (fibre (c S) p).card := by
    apply card_lt_card
    constructor
    · intro T hT
      obtain ⟨_,he,ht⟩ := mem_filter.mp hT
      rcases hc T S he with h|h
      · exact (hq (h ht)).elim
      · exact mem_filter.mpr ⟨mem_univ _,he,h hp⟩
    · intro h
      exact hq (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,rfl,hp⟩))).2.2
  have ranked (p : Fin d) (hp : p ∈ S) (q : Fin d) (hq : q ∉ S) :
      (earlier (c S) q).card < (earlier (c S) p).card := by
    have e := sep p hp q hq
    apply card_lt_card
    exact ⟨fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.trans e⟩,
      fun h => lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,e⟩))).2⟩
  rcases S.eq_empty_or_nonempty with he|hne
  · refine ⟨c S,N,le_rfl,fun p => ?_⟩
    simp [threshold,he,not_le_of_gt (x p (c S) |>.isLt)]
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image (fun q => (earlier (c S) q).card) hne
  exact ⟨c S,_,(bound (c S) p).le,fun q =>
    ⟨fun h => Classical.byContradiction fun hn => Nat.not_le_of_lt (ranked p hp q hn) h, hmin q⟩⟩

lemma feature_bound (h : Shatters M N d) : middle d ≤ M := by
  obtain ⟨x,hx⟩ := h
  choose j t ht fit using hx
  let A := (univ : Finset (Fin d)).powersetCard (d/2)
  have sub (S T : Sub d) (he : j S = j T) (hle : t S ≤ t T) : T ⊆ S := by
    intro p hp
    have hv := (fit T p).mpr hp
    apply (fit S p).mp
    rw [he]; exact hle.trans hv
  have inj : Set.InjOn j ↑A := by
    intro S hs T ht' he
    have cs := (mem_powersetCard.mp hs).2
    have ct := (mem_powersetCard.mp ht').2
    rcases le_total (t S) (t T) with h|h
    · exact (eq_of_subset_of_card_le (sub S T he h) (by omega)).symm
    · exact eq_of_subset_of_card_le (sub T S he.symm h) (by omega)
  have hb := card_le_univ (A.image j)
  rw [card_image_of_injOn inj] at hb
  simpa only [A,middle,card_powersetCard,card_univ,Fintype.card_fin] using hb

lemma middle_lt {s : ℕ} (hd : 1 ≤ d) (hs : d < s) : middle d < middle s := by
  have b : d.choose (d/2+1) > 0 := Nat.choose_pos (by omega)
  calc
    middle d < (d+1).choose (d/2+1) := by rw [Nat.choose_succ_succ]; exact Nat.lt_add_of_pos_right b
    _ ≤ s.choose (d/2+1) := Nat.choose_le_choose _ hs
    _ ≤ middle s := Nat.choose_le_middle _ _

theorem shatters_iff (hN : d ≤ N) : Shatters M N d ↔ middle d ≤ M :=
  ⟨feature_bound,fun h => middle_shatters h hN⟩

theorem exact_dimension (hd : 1 ≤ d) (hN : d ≤ N) : VCExact (middle d) N d := by
  refine ⟨middle_shatters le_rfl hN,fun s hs => le_of_not_gt fun h => ?_⟩
  exact Nat.not_le_of_lt (middle_lt hd h) (feature_bound hs)
end Stable

