import StableCompression.Order

/-! A convenience for working with integer expressions. Only the constructed
samples need supports. A finite comparison table suffices for these samples
even when the rule is written on all integer tuples. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable
variable {M k q : ℕ}

def Canonical (g : Rule (Loc M)) : Prop :=
  ∀ (S : Sample (Loc M)) (z : Loc M) (f : Loc M → Loc M),
    (∀ x ∈ insert z (S.image Prod.fst), ∀ y ∈ insert z (S.image Prod.fst), ∀ j,
      (x j < y j ↔ f x j < f y j)) →
    (g (send f S) (f z) ↔ g S z)

namespace FiniteOrder

def extend (A : Rule (Grid M q)) : Rule (Loc M) := fun S z =>
  ∃ u : Loc M → Grid M q, Agree (diagram S z) id u ∧ pull u A S z

lemma diagram_send (S : Sample (Loc M)) (z : Loc M) (f : Loc M → Loc M) :
    diagram (send f S) (f z) = (diagram S z).image f := by
  simp only [diagram,send,image_insert,image_image,Function.comp_def]

lemma precompose {S : Sample (Loc M)} {z : Loc M} {f : Loc M → Loc M}
    (hf : Agree (diagram S z) id f) {A : Rule (Grid M q)}
    (h : extend A (send f S) (f z)) : extend A S z := by
  obtain ⟨u,hu,he⟩ := h
  rw [diagram_send] at hu
  refine ⟨u ∘ f,?_,?_⟩
  · intro x hx y hy j
    exact (hf _ hx _ hy j).trans
      (hu _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) j)
  · rw [← nested]
    exact he

theorem canonical (A : Rule (Grid M q)) : Canonical (extend A) := by
  intro S z f hf
  refine ⟨precompose (f := f) (S := S) (z := z) hf,?_⟩
  let P := diagram S z
  have hinj : Set.InjOn f (↑P : Set (Loc M)) := by
    intro x hx y hy he
    funext j
    exact le_antisymm
      (le_of_not_gt fun h => (hf _ hy _ hx j).mp h |>.ne (congrFun he.symm j))
      (le_of_not_gt fun h => (hf _ hx _ hy j).mp h |>.ne (congrFun he j))
  let v := Function.invFunOn f (↑P : Set (Loc M))
  have hv (x : Loc M) (hx : x ∈ P) : v (f x) = x := hinj.leftInvOn_invFunOn hx
  have ha : Agree (diagram (send f S) (f z)) id v := by
    rw [diagram_send]
    intro a ha b hb j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [hv x hx,hv y hy]
    exact (hf x hx y hy j).symm
  intro he
  apply precompose ha
  have hs : send v (send f S) = S := by
    simp only [send,image_image]
    refine (image_congr (g := id) ?_).trans image_id
    intro a ha'
    exact Prod.ext (hv _ (mem_insert_of_mem (mem_image_of_mem _ ha'))) rfl
  rw [hs,hv z (mem_insert_self _ _)]
  exact he

lemma preserve {S : Sample (Loc M)} {z : Loc M} {e : Loc M → Grid M q}
    (h : Agree (diagram S z) id e) (hs : Sep S) : Sep (send e S) :=
  sep_send hs _ (fun _ ha _ hb j => (h _ (mem_insert_of_mem (mem_image_of_mem _ ha))
    _ (mem_insert_of_mem (mem_image_of_mem _ hb)) j).mp)

lemma extend_eq {A : Rule (Grid M q)} (hc : Coherent A) {S : Sample (Loc M)}
    (hs : Sep S) {z : Loc M} {e : Loc M → Grid M q}
    (he : Agree (diagram S z) id e) : extend A S z ↔ pull e A S z := by
  refine ⟨?_,fun h => ⟨e,he,h⟩⟩
  rintro ⟨u,hu,h⟩
  exact (hc S z u e (fun x hx y hy j =>
    (hu x hx y hy j).symm.trans (he x hx y hy j))
    (preserve hu hs) (preserve he hs)).mp h

/-- One fixed embedding for the whole sample. It need only preserve comparisons
on the sample together with each single query, separately. -/
theorem local_works {A : Rule (Grid M q)} (hg : Good k A) (hc : Coherent A)
    (S : Sample (Loc M)) (hs : Sep S) (e : Loc M → Grid M q)
    (he : ∀ z, Agree (diagram S z) id e) : Works k (extend A) S := by
  have eq (U : Sample (Loc M)) (hu : U ⊆ S) : extend A U = pull e A U := by
    have hsu : Sep U := by
      obtain ⟨j,hj⟩ := hs
      exact ⟨j,fun a ha b hb => hj a (hu ha) b (hu hb)⟩
    funext z
    apply propext
    apply extend_eq hc hsu
    have sub : diagram U z ⊆ diagram S z := insert_subset_insert z (image_mono _ hu)
    exact fun x hx y hy => he z x (sub hx) y (sub hy)
  have hp := works_pull e (hg _ (preserve (he (fun _ => 0)) hs))
  obtain ⟨hfit,K,hK,hk,hstab⟩ := hp
  refine ⟨?_,K,hK,hk,?_⟩
  · rw [eq S (Subset.refl _)]
    exact hfit
  · intro U hu hu'
    rw [eq U hu', eq S (Subset.refl _)]
    exact hstab U hu hu'

end FiniteOrder
end Stable
