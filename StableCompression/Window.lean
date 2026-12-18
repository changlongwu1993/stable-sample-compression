import StableCompression.Translate

/-! The finite side length used in the text is q = 4 L + 1. To use the
integer translation API, reserve slots for the two exterior query regions
and collapse the empty central interval, only when embedding a sample with
one query. This does not identify any query with a distinct sample value. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable
variable {M k : ℕ} {L : ℤ}

def side (L : ℤ) : ℕ := 4*L.toNat + 1

namespace FiniteOrder
def slot (L a : ℤ) : ℤ :=
  if a ≤ L then max (-2) a + 2 else if 3*L ≤ a then min (4*L) a else L+3

def sampleValue (L a : ℤ) : Prop := (-1 ≤ a ∧ a ≤ L) ∨ (3*L ≤ a ∧ a < 4*L)

lemma compare_slot (hl : 2 ≤ L) (x y : ℤ) (h : sampleValue L x ∨ sampleValue L y) :
    x < y ↔ (slot L x).toNat < (slot L y).toNat := by
  unfold sampleValue at h
  unfold slot
  split_ifs <;> omega

def compress (hl : 2 ≤ L) (x : Loc M) : Grid M (side L) :=
  fun j => ⟨(slot L (x j)).toNat, by unfold side slot; split_ifs <;> omega⟩

lemma sample_range (i : Fin M) (hl : 2 ≤ L) {x : Loc M}
    (hx : x ∈ (data L (rows k L i)).image Prod.fst) (j : Fin M) :
    sampleValue L (x j) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  have hu := (mem_rows.mp hr).1
  have := hu.nn j
  have := hu.bound j
  change sampleValue L (entry L r.2 (r.1 j))
  unfold sampleValue entry
  split_ifs <;> omega

theorem works_rows (hl : 2 ≤ L) {A : Rule (Grid M (side L))}
    (hA : Good k A) (hc : Coherent A) (i : Fin M) :
    Works k (extend A) (data L (rows k L i)) := by
  apply local_works hA hc _ (sep_rows k L i) (compress hl)
  intro z x hx y hy j
  rcases mem_insert.mp hx with rfl|hx
  · rcases mem_insert.mp hy with rfl|hy
    · simp
    · exact compare_slot hl _ _ (Or.inr (sample_range i hl hy j))
  · exact compare_slot hl _ _ (Or.inl (sample_range i hl hx j))

end FiniteOrder

/-- S_i consists of actual labeled points. This equality specifies exactly
which location each pair of indices (u,b) contributes. -/
theorem mem_encoded_sample (i : Fin M) (x : Loc M) (b : Bool) :
    (x,b) ∈ data L (rows k L i) ↔
      ∃ u : Loc M, Admissible L k u ∧ 0 < u i ∧ x = loc L (u,b) := by
  constructor
  · intro h
    obtain ⟨⟨u,a⟩,hr,he⟩ := mem_image.mp h
    obtain ⟨hu,hn⟩ := mem_rows.mp hr
    change (loc L (u,a),a) = (x,b) at he
    have hb : a = b := congrArg Prod.snd he
    subst a
    exact ⟨u,hu,lt_of_le_of_ne (hu.nn i) (Ne.symm hn),(congrArg Prod.fst he).symm⟩
  · rintro ⟨u,hu,hi,rfl⟩
    exact mem_image_of_mem (lab L) (mem_rows.mpr ⟨hu,hi.ne'⟩ : (u,b) ∈ rows k L i)

/-- Opposite labels on the same level vector occur at different locations. -/
theorem paired_distinct (i : Fin M) (u : Loc M) (hu : Admissible L k u) (hi : 0 < u i) :
    loc L (u,false) i < loc L (u,true) i := by
  have := hu.bound i
  simp [loc,entry,hi.ne']
  omega

end Stable
