import StableCompression.Table

/-! Ordered changes and their ranks. Everything in this module works
for an arbitrary finite subset of a linearly ordered domain. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable.Coding
variable {X : Type} [LinearOrder X] {n : ℕ}

def rk (Z : Finset X) (x : X) := (Z.filter fun y => y ≤ x).card
def parity (Z : Finset X) (x : X) : Prop := rk Z x % 2 = 1

lemma marks (U : Finset X) (p : X → Prop) :
    ∃ Z ⊆ U, ∀ x ∈ U, p x ↔ parity Z x := by
  induction U using Finset.induction_on_max with
  | h0 => exact ⟨∅,Subset.refl _,by simp⟩
  | step a U ha ih =>
    obtain ⟨Z,hz,he⟩ := ih
    have small (x : X) (hx : x ∈ Z) : x < a := ha _ (hz hx)
    by_cases h : p a ↔ parity Z a
    · exact ⟨Z,Subset.trans hz (subset_insert _ _),fun x hx => by
        rcases mem_insert.mp hx with rfl|hu
        · exact h
        · exact he x hu⟩
    refine ⟨insert a Z,insert_subset_insert _ hz,fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl|hu
    · have hn : x ∉ Z := fun hx => lt_irrefl _ (small x hx)
      have hf : (Z.filter fun y => y ≤ x) = Z :=
        filter_eq_self.mpr fun y hy => (small y hy).le
      simp only [parity,rk,filter_insert,le_refl,if_true,hf,card_insert_of_not_mem hn] at h ⊢
      by_cases hp : p x <;> simp [hp] at h ⊢ <;> omega
    · simpa only [parity,rk,filter_insert,if_neg (not_le.mpr (ha _ hu))] using he _ hu

lemma rk_strict {Z : Finset X} {x y : X} (hy : y ∈ Z) (h : x < y) : rk Z x < rk Z y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'.trans h.le⟩
  · exact fun sub => not_le.mpr h (mem_filter.mp (sub (mem_filter.mpr ⟨hy,le_refl _⟩))).2

lemma rk_unique {Z : Finset X} {x y : X} (hx : x ∈ Z) (hy : y ∈ Z) (e : rk Z x = rk Z y) :
    x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact ((rk_strict hy h).ne e).elim
  · exact h
  · exact ((rk_strict hx h).ne e.symm).elim

def Increasing (n : ℕ) (z : ℕ → X) : Prop := ∀ i j, i < j → j < n → z i < z j

def record (n : ℕ) (z : ℕ → X) := (range n).image z

lemma Increasing.mem {z : ℕ → X} (_hz : Increasing n z) (i : ℕ) (hi : i < n) :
    z i ∈ record n z := mem_image_of_mem _ (mem_range.mpr hi)

lemma Increasing.inj {z : ℕ → X} (hz : Increasing n z) :
    Set.InjOn z ↑(range n) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact ((hz i j h (mem_range.mp hj)).ne he).elim
  · exact h
  · exact ((hz j i h (mem_range.mp hi)).ne he.symm).elim

lemma Increasing.card {z : ℕ → X} (hz : Increasing n z) :
    (record n z).card = n := by rw [record,card_image_of_injOn hz.inj,card_range]

lemma Increasing.rank {z : ℕ → X} (hz : Increasing n z) {i : ℕ} (hi : i < n) :
    rk (record n z) (z i) = i+1 := by
  have h : ((range n).filter fun j => z j ≤ z i) = range (i+1) := by
    ext j
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨hj,he⟩
      by_contra! h'
      exact (not_le.mpr (hz i j h' hj)) he
    · intro hj
      refine ⟨by omega,?_⟩
      rcases Nat.lt_or_eq_of_le (show j ≤ i by omega) with lt|rfl
      · exact (hz j i lt hi).le
      · exact le_rfl
  rw [rk,record,filter_image,h,card_image_of_injOn,card_range]
  exact hz.inj.mono (show ↑(range (i+1)) ⊆ (↑(range n) : Set ℕ) from
    fun _ hu => mem_range.mpr (lt_of_lt_of_le (mem_range.mp hu) hi))

lemma ordered (Z : Finset X) (a : X) :
    ∃ z : ℕ → X, Increasing Z.card z ∧ record Z.card z = Z := by
  let f := Z.orderEmbOfFin rfl
  let z (n : ℕ) := if h : n < Z.card then f ⟨n,h⟩ else a
  have hz : Increasing Z.card z := by
    intro i j h hj
    simp only [z,dif_pos hj,dif_pos (h.trans hj)]
    exact f.strictMono h
  refine ⟨z,hz,eq_of_subset_of_card_le ?_ hz.card.ge⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  simp only [z,dif_pos (mem_range.mp hi)]
  exact Z.orderEmbOfFin_mem _ _

/-- Find n consecutive marks all to the right or all to the left of a.
On the left we reserve an extra mark as a prefix. The offset determines
the orientation of every adjacent pair. -/
lemma window {Z : Finset X} (a : X) (hc : 2*n+1 < Z.card) :
    ∃ (b : X) (δ : ℕ) (y : ℕ → X) (start : ℕ),
      δ ≤ 1 ∧ (δ = 0 → b = a) ∧ (δ = 1 → b ∈ Z) ∧
      Increasing n y ∧ ∀ i < n, y i ∈ Z ∧ b < y i ∧ (δ = 1 → y i < a) ∧
      rk Z (y i) = start+i+1 := by
  obtain ⟨z,hz,he⟩ := ordered Z a
  have hr (i : ℕ) (hi : i < Z.card) : rk Z (z i) = i+1 := by
    simpa only [he] using hz.rank hi
  have hm (i : ℕ) (hi : i < Z.card) : z i ∈ Z := by simpa only [he] using hz.mem i hi
  by_cases h : z n < a
  · refine ⟨z 0,1,fun i => z (1+i),1,le_rfl,by simp,fun _ => hm _ (by omega),?_,?_⟩
    · exact fun i j h hj => hz _ _ (by omega) (by omega)
    · intro i hi
      refine ⟨hm _ (by omega),hz _ _ (by omega) (by omega),fun _ => ?_,hr _ (by omega)⟩
      rcases Nat.lt_or_eq_of_le (show 1+i ≤ n by omega) with h'|h'
      · exact (hz _ _ h' (by omega)).trans h
      · change z (1+i) < a; rwa [h']
  · refine ⟨a,0,fun i => z (n+1+i),n+1,by decide,fun _ => rfl,by simp,?_,?_⟩
    · exact fun i j h hj => hz _ _ (by omega) (by omega)
    · intro i hi
      exact ⟨hm _ (by omega),lt_of_le_of_lt (le_of_not_gt h) (hz _ _ (by omega) (by omega)),
        by simp,hr _ (by omega)⟩
end Stable.Coding
