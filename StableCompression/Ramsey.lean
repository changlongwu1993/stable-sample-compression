import StableCompression.Basic
import Mathlib.Tactic.ByContra

/-! Finite hypergraph Ramsey theorem. The recursive bound is deliberately
coarse. We also define the least sufficient size. No compactness argument is used. -/
open Finset
open scoped Classical
namespace Stable.Ramsey

def iterateSize (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => F (iterateSize F m) + 1

def bound (c : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | r+1 => fun b => iterateSize (bound c r) (b*c+1)

def Arrow (c r b n : ℕ) : Prop :=
  ∀ {N : ℕ} (X : Finset (Fin N)), n ≤ X.card →
    ∀ {C : Type} [Fintype C] [Inhabited C], Fintype.card C ≤ c →
    ∀ χ : Finset (Fin N) → C, ∃ Y ⊆ X, Y.card = b ∧
      ∀ U ⊆ Y, U.card = r → ∀ V ⊆ Y, V.card = r → χ U = χ V

theorem finite (c r b : ℕ) : Arrow c r b (bound c r b) := by
  induction r generalizing b with
  | zero =>
    intro N X h C _ _ _ χ
    obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (show b ≤ X.card from h)
    exact ⟨Y,hY,hy,fun U _ hU V _ hV => by rw [card_eq_zero.mp hU,card_eq_zero.mp hV]⟩
  | succ r ih =>
    intro N X h C _ _ hc χ
    -- First pick many vertices so that each edge has the color of a designated vertex.
    have select (m : ℕ) (Z : Finset (Fin N)) (hz : iterateSize (bound c r) m ≤ Z.card) :
        ∃ T ⊆ Z, T.card = m ∧ ∃ f : Fin N → C,
          ∀ U ⊆ T, U.card = r+1 → ∃ a ∈ U, χ U = f a := by
      induction m generalizing Z with
      | zero =>
        refine ⟨∅,empty_subset _,card_empty,fun _ => default,fun U hU hu => ?_⟩
        have := card_le_card hU
        rw [card_empty] at this
        omega
      | succ m recm =>
        rw [iterateSize] at hz
        obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Z.card by omega)
        have he : bound c r (iterateSize (bound c r) m) ≤ (Z.erase a).card := by
          rw [card_erase_of_mem ha]
          omega
        obtain ⟨Y,hY,hy,mono⟩ := ih _ _ he hc (fun U => χ (insert a U))
        obtain ⟨T,hT,ht,f,hf⟩ := recm Y (ge_of_eq hy)
        have na : a ∉ T := fun h' => ((mem_erase.mp (hY (hT h'))).1 rfl)
        let d := if hw : ∃ U ⊆ Y, U.card = r then χ (insert a hw.choose) else default
        refine ⟨insert a T,insert_subset ha (Subset.trans hT (Subset.trans hY (erase_subset _ _))),
          by rw [card_insert_of_not_mem na,ht],fun x => if x = a then d else f x,?_⟩
        intro U hU hu
        by_cases hau : a ∈ U
        · have sub : U.erase a ⊆ Y := by
            intro x hx
            exact hT ((mem_insert.mp (hU (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1)
          have hr : (U.erase a).card = r := by rw [card_erase_of_mem hau,hu]; omega
          have hw : ∃ V ⊆ Y, V.card = r := ⟨_,sub,hr⟩
          refine ⟨a,hau,?_⟩
          simp only [if_true,d,dif_pos hw]
          have e := mono _ sub hr _ hw.choose_spec.1 hw.choose_spec.2
          simpa only [insert_erase hau] using e
        · have sub : U ⊆ T := fun x hx => (mem_insert.mp (hU hx)).resolve_left
              (fun e => hau (e ▸ hx))
          obtain ⟨x,hx,eq⟩ := hf _ sub hu
          exact ⟨x,hx,by simp only [if_neg (show x ≠ a from fun e => hau (e ▸ hx)),eq]⟩
    obtain ⟨T,hT,ht,f,hf⟩ := select (b*c+1) X h
    have large : ∃ d, b ≤ (T.filter fun a => f a = d).card := by
      apply Classical.byContradiction; intro small
      have hd := card_le_mul_card_image_of_maps_to (f := f) (s := T) (t := univ)
        (fun a _ => mem_univ _) b (fun d _ => (lt_of_not_ge (fun h => small ⟨d,h⟩)).le)
      rw [ht,card_univ] at hd
      exact Nat.not_succ_le_self _ (hd.trans (Nat.mul_le_mul_left b hc))
    obtain ⟨d,hd⟩ := large
    obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq hd
    have sub : Y ⊆ T := Subset.trans hY (filter_subset _ _)
    have same (U : Finset (Fin N)) (hs : U ⊆ Y) (hu : U.card = r+1) : χ U = d := by
      obtain ⟨a,ha,he⟩ := hf U (Subset.trans hs sub) hu
      exact he.trans (mem_filter.mp (hY (hs ha))).2
    exact ⟨Y,Subset.trans sub hT,hy,fun U hu eu V hv ev =>
      (same U hu eu).trans (same V hv ev).symm⟩

theorem exists_arrow (c r b : ℕ) : ∃ n, Arrow c r b n := ⟨_,finite c r b⟩

noncomputable def number (r b c : ℕ) := Nat.find (exists_arrow c r b)

theorem number_spec (r b c : ℕ) : Arrow c r b (number r b c) :=
  Nat.find_spec (exists_arrow c r b)

theorem number_le (r b c : ℕ) : number r b c ≤ bound c r b :=
  Nat.find_min' (exists_arrow c r b) (finite c r b)
end Stable.Ramsey
