import StableCompression.Rows

/-! Simultaneous shifts of all high levels in a coordinate. A gap common
to the support prevents crossings, and the masked row sums are invariant. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable

variable {M k : ℕ} {L H t : ℤ} {R : Finset (Row M)} {i j : Fin M}

def mask (t : ℤ) (r : Row M) := univ.filter (fun j => t ≤ r.1 j)

def adjust (t u v : ℤ) := u + if t ≤ u then v else 0

def shift (t : ℤ) (v : Loc M) (r : Row M) : Row M :=
  (fun j => adjust t (r.1 j) (v j), r.2)

structure Band (L H t : ℤ) (R : Finset (Row M)) : Prop where
  hp : 0 < H
  tp : 1 ≤ t
  big : t+2*H < L
  gap : ∀ r ∈ R, ∀ j, r.1 j < t ∨ t + 3*H < r.1 j

structure Motion (H t : ℤ) (R : Finset (Row M)) (v : Loc M) : Prop where
  bound : ∀ j, -H ≤ v j ∧ v j ≤ H
  kernel : ∀ r ∈ R, ∑ j ∈ mask t r, v j = 0

variable {v : Loc M}

lemma Motion.neg (hv : Motion H t R v) : Motion H t R (-v) := by
  constructor
  · intro j; rw [Pi.neg_apply]; have := hv.bound j; omega
  · intro r hr
    simp only [Pi.neg_apply,sum_neg_distrib,hv.kernel r hr,neg_zero]

lemma Band.shift_mem (hs : Band L H t R) (hv : Motion H t R v)
    (hR : R ⊆ rows k L i) {r : Row M} (hr : r ∈ R) :
    shift t v r ∈ rows k L i := by
  obtain ⟨h,hi⟩ := mem_rows.mp (hR hr)
  have stable (j : Fin M) :
      0 ≤ adjust t (r.1 j) (v j) ∧ (adjust t (r.1 j) (v j) = 0 ↔ r.1 j = 0) := by
    have := hv.bound j
    have := hs.gap r hr j
    have := h.nn j
    have := hs.hp
    have := hs.tp
    unfold adjust
    split <;> omega
  refine mem_rows.mpr ⟨⟨fun j => (stable j).1, ?_, ?_⟩, mt (stable i).2.mp hi⟩
  · have he := hv.kernel r hr
    rw [mask,sum_filter] at he
    simp only [shift,adjust,sum_add_distrib,he,add_zero]
    exact h.total
  · have he : inactive (shift t v r).1 = inactive r.1 := by
      ext j; rw [mem_inactive,mem_inactive]; exact (stable j).2
    rw [he]; exact h.few

/-- c is t in the query coordinate and t+1 in every other coordinate. -/
def cut (t : ℤ) (j l : Fin M) := if l = j then t else t+1

lemma cut_bounds (t : ℤ) (j l : Fin M) : t ≤ cut t j l ∧ cut t j l ≤ t+1 := by
  unfold cut; split <;> omega

def slide (L c w x : ℤ) : ℤ :=
  if x < c then x else if x ≤ 2*L then x+w else if 4*L-x < c then x else x-w

def transform (L t : ℤ) (j : Fin M) (v : Loc M) (z : Loc M) : Loc M :=
  fun l => slide L (cut t j l) (v l) (z l)

/-- The two sides are far apart. In a coordinate moving outwards,
leave a band between moving values and fixed values. -/
def Safe (L H c w x : ℤ) : Prop :=
  (x ≤ L ∧ (x < c ∨ c+H ≤ x ∨ 0 ≤ w)) ∨
  (4*L-x ≤ L ∧ (4*L-x < c ∨ c+H ≤ 4*L-x ∨ 0 ≤ w))

lemma slide_lt {c w x y : ℤ} (h₁ : 0 < H) (h₂ : c+H < L)
    (hw : -H ≤ w ∧ w ≤ H) (hx : Safe L H c w x) (hy : Safe L H c w y)
    (hc : 0 < c) :
    x < y ↔ slide L c w x < slide L c w y := by
  unfold Safe at hx hy
  unfold slide
  split_ifs <;> omega

lemma entry_slide {c w u : ℤ} (b : Bool) (hp : 0 < H) (ht : 1 ≤ t)
    (hl : t+2*H < L) (hc : t ≤ c ∧ c ≤ t+1) (hw : -H ≤ w ∧ w ≤ H)
    (hu : u ≤ L) (hgap : u < t ∨ t + 2*H < u) :
    Safe L H c w (entry L b u) ∧
    slide L c w (entry L b u) = entry L b (adjust t u w) := by
  by_cases e : u = 0
  · subst u
    simp only [entry,adjust,if_neg (show ¬t ≤ 0 by omega),add_zero,if_true]
    exact ⟨Or.inl ⟨by omega,Or.inl (by omega)⟩,if_pos (by omega)⟩
  have e' : adjust t u w ≠ 0 := by unfold adjust; split <;> omega
  simp only [entry, if_neg e, if_neg e']
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    unfold Safe slide adjust <;> split_ifs <;> omega

lemma Band.loc_slide (hs : Band L H t R) (hv : Motion H t R v)
    (j : Fin M) (r : Row M) (hu : ∀ l, r.1 l ≤ L)
    (gap : ∀ l, r.1 l < t ∨ t + 2*H < r.1 l) :
    (∀ l, Safe L H (cut t j l) (v l) (loc L r l)) ∧
    transform L t j v (loc L r) = loc L (shift t v r) := by
  have aux (l : Fin M) := entry_slide r.2 hs.hp hs.tp hs.big
    (cut_bounds t j l) (hv.bound l) (hu l) (gap l)
  exact ⟨fun l => (aux l).1, funext fun l => (aux l).2⟩

lemma Band.undo (hs : Band L H t R) (hv : Motion H t R v) {r : Row M} (hr : r ∈ R) :
    shift t v (shift t (-v) r) = r := by
  refine Prod.ext (funext fun l => ?_) rfl
  have := hs.gap r hr l
  have := hs.hp
  have := hv.bound l
  simp only [shift,adjust,Pi.neg_apply]
  split_ifs <;> omega

lemma send_data {A : Finset (Row M)} {f : Loc M → Loc M} {p : Row M → Row M}
    (h : ∀ r ∈ A, f (loc L r) = loc L (p r)) (hb : ∀ r, (p r).2 = r.2) :
    send f (data L A) = data L (A.image p) := by
  unfold send data
  rw [image_image,image_image]
  refine image_congr fun r hr => ?_
  exact Prod.ext (h r hr) (hb r).symm

end Stable

