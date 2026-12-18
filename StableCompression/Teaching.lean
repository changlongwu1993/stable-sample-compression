import StableCompression.Schemes

/-! Recursive and non-clashing teaching on the actual class of functions.
In particular equivalent presentations of the two constants count only once. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable
variable {M N k : ℕ}

abbrev Concept (M N : ℕ) :=
  {p : Grid M N → Prop // ∃ j, ∃ t ≤ N, p = threshold j t}

def Teaching (k : ℕ) (T : Concept M N → Sample (Grid M N)) : Prop :=
  ∀ h, (T h).card ≤ k ∧ Fits (T h) h.val

/-- Larger ranks are taught earlier. -/
def Recursive (M N k : ℕ) : Prop :=
  ∃ (rank : Concept M N → ℕ) (T : Concept M N → Sample (Grid M N)),
    Function.Injective rank ∧ Teaching k T ∧
    ∀ h g, rank g ≤ rank h → Fits (T h) g.val → h = g

def Nonclashing (M N k : ℕ) : Prop :=
  ∃ T : Concept M N → Sample (Grid M N), Teaching k T ∧
    ∀ h g, Fits (T h) g.val → Fits (T g) h.val → h = g

lemma recursive_nonclashing (h : Recursive M N k) : Nonclashing M N k := by
  obtain ⟨r,T,_,hT,he⟩ := h
  refine ⟨T,hT,fun p q hp hq => ?_⟩
  rcases le_total (r q) (r p) with l|l
  · exact he p q l hp
  · exact (he q p l hq).symm

lemma teach_point (j : Fin M) (t : ℕ) (ht : t ≤ N) :
    ∃ K : Sample (Grid M N), K.card ≤ 1 ∧ Fits K (threshold j t) ∧
      ∀ l s, s ≤ t → Fits K (threshold l s) → (threshold j t : Grid M N → Prop) = threshold l s := by
  by_cases e : t = 0
  · subst t
    exact ⟨∅,by simp,by simp [Fits],fun l s hs _ => by
      have : s = 0 := by omega
      simp [this,funext_iff,threshold]⟩
  let x (l : Fin M) : Fin N := if l = j then ⟨t-1,by omega⟩ else ⟨N-1,by omega⟩
  have hj : (x j).val = t-1 := by simp [x]
  refine ⟨{(x,false)},by simp,?_,?_⟩
  · simp [Fits,threshold,hj]; omega
  · intro l s hs hf
    have lt : (x l).val < s := by simpa [Fits,threshold] using hf
    by_cases he : l = j
    · subst l; rw [hj] at lt; rw [show s = t by omega]
    · have h : (x l).val = N-1 := by simp [x,he]
      have h' : s = N := by omega
      have h'' : t = N := by omega
      rw [h',h'']
      funext z
      exact propext (iff_of_false (not_le.mpr (z j).isLt) (not_le.mpr (z l).isLt))

theorem recursive_one (M N : ℕ) : Recursive M N 1 := by
  choose j t ht he using fun h : Concept M N => h.property
  choose T hsize hfit hdist using fun h => teach_point (j h) (t h) (ht h)
  let I := Fintype.equivFin (Concept M N)
  let r (h : Concept M N) := t h * Fintype.card (Concept M N) + (I h).val
  have mono {h g : Concept M N} (l : r g ≤ r h) : t g ≤ t h := by
    by_contra! hi
    have h₁ := Nat.mul_le_mul_right (Fintype.card (Concept M N)) hi
    rw [Nat.succ_mul] at h₁
    have h₂ := (I h).isLt
    unfold r at l
    omega
  have inj : Function.Injective r := by
    intro h g e
    have eq : t h = t g := le_antisymm (mono e.le) (mono e.ge)
    unfold r at e
    rw [eq] at e
    exact I.injective (Fin.ext (Nat.add_left_cancel e))
  refine ⟨r,T,inj,fun h => ⟨hsize h,by rw [he h]; exact hfit h⟩,fun h g l hf => ?_⟩
  apply Subtype.ext
  rw [he h,he g]
  rw [he g] at hf
  exact hdist h _ _ (mono l) hf

theorem nonclashing_positive (hm : 0 < M) (hn : 0 < N) (h : Nonclashing M N k) : 1 ≤ k := by
  by_contra! hk
  obtain ⟨T,hT,hd⟩ := h
  have e (p : Concept M N) : T p = ∅ := card_eq_zero.mp (by have := (hT p).1; omega)
  let j : Fin M := ⟨0,hm⟩
  let p : Concept M N := ⟨threshold j 0,j,0,Nat.zero_le _,rfl⟩
  let q : Concept M N := ⟨threshold j N,j,N,le_rfl,rfl⟩
  have eq := hd p q (by simp [e,Fits]) (by simp [e,Fits])
  let x : Grid M N := fun _ => ⟨0,hn⟩
  have hv : p.val x := Nat.zero_le _
  rw [eq] at hv
  exact (not_le.mpr hn) hv

theorem teaching_one (hm : 0 < M) (hn : 0 < N) :
    Recursive M N 1 ∧ Nonclashing M N 1 ∧ ¬ Recursive M N 0 ∧ ¬ Nonclashing M N 0 := by
  have h := recursive_one M N
  have h' : ¬Nonclashing M N 0 := fun h0 => Nat.not_succ_le_zero _ (nonclashing_positive hm hn h0)
  exact ⟨h,recursive_nonclashing h,fun h0 => h' (recursive_nonclashing h0),h'⟩
end Stable
