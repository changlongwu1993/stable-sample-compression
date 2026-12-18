import StableCompression.Shift

open Finset
open scoped Classical
noncomputable section
namespace Stable

variable {M k : ℕ} {L H t : ℤ} {R : Finset (Row M)} {i j : Fin M}
  {v : Loc M} {g : Rule (Loc M)}

structure Fixed (g : Rule (Loc M)) (k : ℕ) (L : ℤ) (i : Fin M) (R : Finset (Row M)) : Prop where
  sub : R ⊆ rows k L i
  stable : ∀ A, R ⊆ A → A ⊆ rows k L i → g (data L A) = g (data L R)

/-- Both enlarged samples contain the initial support. An order-preserving
translation takes the negative enlargement to the positive enlargement. -/
lemma Fixed.translate (h : Fixed g k L i R) (hg : Canonical g)
    (hs : Band L H t R) (hv : Motion H t R v) (j : Fin M)
    {z : Loc M} (hz : ∀ l, Safe L H (cut t j l) (v l) (z l)) :
    g (data L R) (transform L t j v z) ↔ g (data L R) z := by
  let A (w : Loc M) := R ∪ R.image (shift t w)
  have stable (w : Loc M) (hw : Motion H t R w) : g (data L (A w)) = g (data L R) := by
    refine h.stable _ subset_union_left (union_subset h.sub ?_)
    intro r hr
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hr
    exact hs.shift_mem hw h.sub hs'
  have gap (r : Row M) (hr : r ∈ A (-v)) (l : Fin M) : r.1 l < t ∨ t+2*H < r.1 l := by
    have := hs.hp
    rcases mem_union.mp hr with hr|hr
    · have := hs.gap r hr l
      omega
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
      have := hs.gap a ha l
      have := hv.bound l
      simp only [shift,adjust,Pi.neg_apply]
      split <;> omega
  have sub : A (-v) ⊆ rows k L i := by
    refine union_subset h.sub ?_
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    exact hs.shift_mem hv.neg h.sub ha
  have aux (r : Row M) (hr : r ∈ A (-v)) :=
    hs.loc_slide hv j r (mem_rows.mp (sub hr)).1.bound (gap r hr)
  have img : (A (-v)).image (shift t v) = A v := by
    have inv : (R.image (shift t (-v))).image (shift t v) = R := by
      rw [image_image]
      exact (image_congr (g := id) (fun _ hr => hs.undo hv hr)).trans image_id
    unfold A
    rw [image_union,inv,union_comm]
  have moved : send (transform L t j v) (data L (A (-v))) = data L (A v) :=
    (send_data (p := shift t v) (fun r hr => (aux r hr).2) (fun _ => rfl)).trans
      (congrArg (data L) img)
  have safe (x : Loc M) (hx : x ∈ insert z ((data L (A (-v))).image Prod.fst))
      (l : Fin M) : Safe L H (cut t j l) (v l) (x l) := by
    rcases mem_insert.mp hx with rfl|hx
    · exact hz _
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    exact (aux r hr).1 l
  have ord := hg (data L (A (-v))) z (transform L t j v) (by
    intro x hx y hy l
    have := cut_bounds t j l
    have := hs.big
    have := hs.hp
    have := hs.tp
    exact slide_lt hs.hp (by omega) (hv.bound l) (safe _ hx l) (safe _ hy l) (by omega))
  rw [moved,stable _ hv,stable _ hv.neg] at ord
  exact ord

/-- The other coordinates of the query are pinned at the edges of the band. -/
def Pinned (L t x : ℤ) := x = -1 ∨ x = t ∨ x = 4*L-t

lemma pin_slide {w x : ℤ} (hp : 0 < H) (ht : 1 ≤ t) (hl : t+2*H < L)
    (hx : Pinned L t x) :
    Safe L H (t+1) w x ∧ slide L (t+1) w x = x := by
  unfold Safe slide Pinned at *
  split_ifs <;> omega

lemma aim_slide {p w : ℤ} (b : Bool) (hp : 0 < H) (ht : 1 ≤ t)
    (hl : t+2*H < L) (hw : 0 < w) (h₁ : t ≤ p) (h₂ : p ≤ L) :
    Safe L H t w (entry L b p) ∧ slide L t w (entry L b p) = entry L b (p+w) := by
  cases b <;> simp only [entry,if_neg (show p ≠ 0 by omega),
    if_neg (show p+w ≠ 0 by omega),Bool.false_eq_true,if_false,if_true] <;>
    unfold Safe slide <;> split_ifs <;> omega

lemma Fixed.step (h : Fixed g k L i R) (hg : Canonical g)
    (hs : Band L H t R) (hv : Motion H t R v) (hj : 0 < v j)
    (x : Loc M) (hx : ∀ l, l ≠ j → Pinned L t (x l))
    (b : Bool) {p : ℤ} (hp : t ≤ p) (hu : p ≤ L) :
    g (data L R) (Function.update x j (entry L b (p+v j))) ↔
    g (data L R) (Function.update x j (entry L b p)) := by
  let z := Function.update x j (entry L b p)
  have he (l : Fin M) : Safe L H (cut t j l) (v l) (z l) ∧
      transform L t j v z l = Function.update x j (entry L b (p+v j)) l := by
    by_cases e : l = j
    · subst l
      simpa only [transform,cut,if_pos,z,Function.update_self] using
        aim_slide b hs.hp hs.tp hs.big hj hp hu
    · simpa only [transform,cut,if_neg e,z,Function.update_of_ne e] using
        pin_slide (w := v l) hs.hp hs.tp hs.big (hx l e)
  have eq := h.translate hg hs hv j (z := z) (fun l => (he l).1)
  rw [show transform L t j v z = _ from funext fun l => (he l).2] at eq
  exact eq

end Stable

