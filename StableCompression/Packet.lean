import StableCompression.Marks
/-! An unordered set carries an anchor, a prefix ruling out the parity decoder,
and one choice from each of q pairs. The cardinality identifies the anchor end. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable.Coding
variable {X : Type} [LinearOrder X] {r q : ℕ}

def Frame (r : ℕ) (Z : Finset X) (a : X) (p : Fin q → X) : Prop :=
  a ∈ Z ∧
  ((Z.card = 1+2*r+q ∧ rk Z a = 1) ∨ (Z.card = 1+2*r+q+1 ∧ rk Z a = Z.card)) ∧
  ∀ i, p i ∈ Z ∧ rk Z (p i) = 2*r+i.val+2

lemma frame_unique {Z : Finset X} {a b : X} {p p' : Fin q → X}
    (h : Frame r Z a p) (h' : Frame r Z b p') : a = b ∧ p = p' := by
  obtain ⟨ha,h₁,hp⟩ := h
  obtain ⟨hb,h₂,hp'⟩ := h'
  refine ⟨rk_unique ha hb (by rcases h₁ with h|h <;> rcases h₂ with g|g <;> omega),?_⟩
  funext i
  exact rk_unique (hp i).1 (hp' i).1 ((hp i).2.trans (hp' i).2.symm)

/-- In each triple include the middle point, with the point to its left
for bit 1 and the point to its right for bit 0. -/
def offset (W : Finset (Fin r)) (i : ℕ) : ℕ := if i ∈ W.image Fin.val then 0 else 1
def bit (w : Fin q → Bool) (i : ℕ) : ℕ := if h : i < q then (w ⟨i,h⟩).toNat else 0

def pick (W : Finset (Fin r)) (w : Fin q → Bool) (i : ℕ) :=
  if i < 2*r then 3*(i/2)+i%2+offset W (i/2)
  else 3*r+2*(i-2*r)+bit w (i-2*r)

lemma off_le (W : Finset (Fin r)) (i : ℕ) : offset W i ≤ 1 := by unfold offset; split <;> decide
lemma bit_le (w : Fin q → Bool) (i : ℕ) : bit w i ≤ 1 := by
  unfold bit
  split
  · apply Bool.toNat_le
  · exact Nat.zero_le _

lemma pick_bound (W : Finset (Fin r)) (w : Fin q → Bool) {i : ℕ} (hi : i < 2*r+q) :
    pick W w i < 3*r+2*q := by
  have := off_le W (i/2)
  have := bit_le w (i-2*r)
  unfold pick
  split <;> omega

lemma pick_strict (W : Finset (Fin r)) (w : Fin q → Bool) {i j : ℕ} (h : i < j) :
    pick W w i < pick W w j := by
  have h1 := off_le W (i/2)
  have h2 := bit_le w (i-2*r)
  unfold pick
  by_cases he : i/2 = j/2
  · rw [he]
    split_ifs <;> omega
  · split_ifs <;> omega

def assemble (a b : X) (y : ℕ → X) (W : Finset (Fin r)) (w : Fin q → Bool) (i : ℕ) :=
  if i = 0 then b else if i ≤ 2*r+q then y (pick W w (i-1)) else a

def center (y : ℕ → X) (i : Fin r) := y (3*i.val+1)
def endpoint (r : ℕ) (y : ℕ → X) (i : Fin q) (c : Bool) := y (3*r+2*i.val+c.toNat)

lemma packet {Z : Finset X} {a b : X} {δ : ℕ} {y : ℕ → X} (hd : δ ≤ 1)
    (hb : δ = 0 → b = a) (hb' : δ = 1 → b ∈ Z)
    (hy : Increasing (3*r+2*q) y)
    (h : ∀ i < 3*r+2*q, y i ∈ Z ∧ b < y i ∧ (δ = 1 → y i < a))
    (W : Finset (Fin r)) (w : Fin q → Bool) (hr : 0 < r) :
    ∃ V ⊆ insert a Z, V.card ≤ 2+2*r+q ∧
      Frame r V a (fun i => endpoint r y i (w i)) ∧
      ∀ i : Fin r, center y i ∈ V ∧ (parity V (center y i) ↔ i ∈ W) := by
  let n := 1+2*r+q+δ
  let z := assemble a b y W w
  have first : z 0 = b := by simp [z,assemble]
  have mid (i : ℕ) (hi : 0 < i) (hi' : i ≤ 2*r+q) :
      z i = y (pick W w (i-1)) := by simp [z,assemble,hi.ne',hi']
  have last (i : ℕ) (hi : 2*r+q < i) : z i = a := by
    simp [z,assemble,show i ≠ 0 by omega,not_le.mpr hi]
  have hz : Increasing n z := by
    intro i j hij hj
    unfold n at hj
    by_cases e : i = 0
    · rw [e,first]
      by_cases h' : j ≤ 2*r+q
      · rw [mid j (by omega) h']
        exact (h _ (pick_bound W w (by omega))).2.1
      · rw [last _ (by omega)]
        have h0 := h 0 (by omega)
        exact h0.2.1.trans (h0.2.2 (by omega))
    rw [mid i (by omega) (by omega)]
    by_cases h' : j ≤ 2*r+q
    · rw [mid j (by omega) h']
      exact hy _ _ (pick_strict W w (by omega)) (pick_bound W w (by omega))
    · rw [last _ (by omega)]
      exact (h _ (pick_bound W w (by omega))).2.2 (by omega)
  have anchor : a ∈ record n z ∧
      ((n = 1+2*r+q ∧ rk (record n z) a = 1) ∨
       (n = 1+2*r+q+1 ∧ rk (record n z) a = n)) := by
    rcases show δ = 0 ∨ δ = 1 by omega with e|e
    · have he : z 0 = a := first.trans (hb e)
      have hi : 0 < n := by unfold n; omega
      exact ⟨he ▸ hz.mem 0 hi,Or.inl ⟨by unfold n; omega,he ▸ hz.rank hi⟩⟩
    · have hi : 1+2*r+q < n := by unfold n; omega
      have he := last (1+2*r+q) (by omega)
      exact ⟨he ▸ hz.mem _ hi,Or.inr ⟨by unfold n; omega,by
        rw [← he,hz.rank hi]; unfold n; omega⟩⟩
  refine ⟨record n z,?_,by rw [hz.card]; unfold n; omega,⟨anchor.1,by rw [hz.card]; exact anchor.2,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases he : i = 0
    · rw [he,first]
      rcases show δ = 0 ∨ δ = 1 by omega with e|e
      · rw [hb e]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hb' e)
    by_cases h' : i ≤ 2*r+q
    · rw [mid i (by omega) h']
      exact mem_insert_of_mem (h _ (pick_bound W w (by omega))).1
    · rw [last _ (by omega)]
      exact mem_insert_self _ _
  · intro i
    have hi : 2*r+i.val+1 < n := by unfold n; omega
    have he : z (2*r+i.val+1) = endpoint r y i (w i) := by
      rw [mid _ (by omega) (by omega)]
      simp [pick,bit,endpoint,show ¬2*r+i.val < 2*r by omega,i.isLt]
    dsimp only
    rw [← he]
    exact ⟨hz.mem _ hi,hz.rank hi⟩
  · intro i
    have eq : i.val ∈ W.image Fin.val ↔ i ∈ W := by simp [Fin.val_injective.eq_iff]
    by_cases e : i ∈ W
    · have hi : 2*i.val+2 < n := by unfold n; omega
      have he : z (2*i.val+2) = center y i := by
        rw [mid _ (by omega) (by omega)]
        simp only [pick,show 2*i.val+2-1 = 2*i.val+1 by omega,if_pos (show 2*i.val+1 < 2*r by omega),
          show (2*i.val+1)/2 = i.val by omega, show (2*i.val+1)%2 = 1 by omega,offset,if_pos (eq.mpr e),Nat.add_zero,center]
      rw [← he,parity,hz.rank hi]
      exact ⟨hz.mem _ hi,iff_of_true (by omega) e⟩
    · have hi : 2*i.val+1 < n := by unfold n; omega
      have he : z (2*i.val+1) = center y i := by
        rw [mid _ (by omega) (by omega)]
        simp only [pick,Nat.add_sub_cancel,if_pos (show 2*i.val < 2*r by omega),
          show (2*i.val)/2 = i.val by omega,show (2*i.val)%2 = 0 by omega,offset,
          if_neg (mt eq.mp e),Nat.add_zero,center]
      rw [← he,parity,hz.rank hi]
      exact ⟨hz.mem _ hi,iff_of_false (by omega) e⟩
end Stable.Coding
