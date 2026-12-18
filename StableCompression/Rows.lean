import StableCompression.Counting

/-! The finite integer construction in Section 3 of the paper.
Zero is inactive. Both labels at the same level vector occur in every sample
whose coordinate is active. Only the sum of levels is budgeted. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable
variable {M k : ℕ} {L : ℤ}

abbrev Row (M : ℕ) := Loc M × Bool

def inactive (u : Loc M) : Finset (Fin M) := univ.filter (fun j => u j = 0)

@[simp] lemma mem_inactive {u : Loc M} {i : Fin M} : i ∈ inactive u ↔ u i = 0 := by
  simp [inactive]

structure Admissible (L : ℤ) (k : ℕ) (u : Loc M) : Prop where
  nn : ∀ i, 0 ≤ u i
  total : ∑ i, u i ≤ L
  few : (inactive u).card ≤ k

lemma Admissible.bound {u : Loc M} (h : Admissible L k u) (i : Fin M) : u i ≤ L :=
  le_trans (single_le_sum (s := univ) (f := u) (fun j _ => h.nn j) (mem_univ i)) h.total

/-- Left level u and right level 4L-u have opposite labels.
Inactive positions are encoded by the same value -1. -/
def entry (L : ℤ) (b : Bool) (u : ℤ) : ℤ :=
  if u = 0 then -1 else if b then 4*L-u else u

def loc (L : ℤ) (r : Row M) : Loc M := fun j => entry L r.2 (r.1 j)

def lab (L : ℤ) (r : Row M) : Loc M × Bool := (loc L r, r.2)

def data (L : ℤ) (R : Finset (Row M)) : Sample (Loc M) := R.image (lab L)

def allRows (M k : ℕ) (L : ℤ) : Finset (Row M) :=
  let levels := (univ : Finset (Grid M (L.toNat+1))).image
    (fun x i => ((x i).val : ℤ))
  (levels.filter (Admissible L k)) ×ˢ univ

def rows (k : ℕ) (L : ℤ) (i : Fin M) : Finset (Row M) :=
  (allRows M k L).filter fun r => r.1 i ≠ 0

@[simp] lemma mem_rows {r : Row M} {i : Fin M} :
    r ∈ rows k L i ↔ Admissible L k r.1 ∧ r.1 i ≠ 0 := by
  rw [rows,mem_filter]
  refine and_congr ?_ Iff.rfl
  unfold allRows
  simp only [mem_product,mem_filter,mem_univ,and_true]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  let v (j : Fin M) : Fin (L.toNat+1) := ⟨(r.1 j).toNat, by have := h.bound j; omega⟩
  exact mem_image.mpr ⟨v,mem_univ _,funext fun j => Int.toNat_of_nonneg (h.nn j)⟩

lemma sep_rows (k : ℕ) (L : ℤ) (i : Fin M) : Sep (data L (rows k L i)) := by
  refine ⟨i, ?_⟩
  intro a ha b hb hn hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨hx,ex⟩ := mem_rows.mp hx
  obtain ⟨hy,ey⟩ := mem_rows.mp hy
  change x.2 = false at hn
  change y.2 = true at hp
  simp only [lab,loc,entry,ex,ey,hn,hp,if_false,if_true,Bool.false_eq_true]
  have := hx.nn i
  have := hx.bound i
  have := hy.bound i
  omega

/-- A bound on the incoming degree follows by double counting. -/
lemma low_degree {d : ℕ} (hM : 0 < M) (E : Fin M → Finset (Fin M))
    (hd : ∀ i, (E i).card ≤ d) :
    ∃ i, (univ.filter (fun j => i ∈ E j)).card ≤ d := by
  letI : NeZero M := ⟨hM.ne'⟩
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
    (f := fun _ : Fin M => d) (g := fun i => (univ.filter fun j => i ∈ E j).card)
    (fun i _ => h i)
  have sum_eq : ∑ i, (univ.filter (fun j => i ∈ E j)).card = ∑ j, (E j).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  rw [sum_eq] at hlt
  exact not_lt_of_ge (sum_le_sum (fun i _ => hd i)) hlt

/-- The support, lifted to rows, forces a prediction on every admissible
row, including those omitted by the original separating coordinate. -/
theorem overlap (hM : 2*k*k+k < M) (L : ℤ) {g : Rule (Loc M)} (hg : Good k g) :
    ∃ i : Fin M, ∃ R : Finset (Row M), R ⊆ rows k L i ∧ R.card ≤ k ∧
      (∀ A, R ⊆ A → A ⊆ rows k L i → g (data L A) = g (data L R)) ∧
      (∀ r : Row M, Admissible L k r.1 → (g (data L R) (loc L r) ↔ r.2 = true)) := by
  have hs (i : Fin M) :
      ∃ R ⊆ rows k L i, R.card ≤ k ∧
        ∀ A, R ⊆ A → A ⊆ rows k L i → g (data L A) = g (data L (rows k L i)) := by
    obtain ⟨_,K,hK,hc,hstab⟩ := hg _ (sep_rows k L i)
    obtain ⟨R,hr,hl,hsub⟩ := small_lift (f := lab L) hK
    exact ⟨R,hr,hl.trans hc,fun A ha hb =>
      hstab _ (Subset.trans hsub (image_mono _ ha)) (image_mono _ hb)⟩
  choose R hR hcard hstab using hs
  let E (i : Fin M) := (R i).biUnion fun r => inactive r.1
  have hd (i : Fin M) : (E i).card ≤ k*k := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _r ∈ R i, k := sum_le_sum fun r hr => (mem_rows.mp (hR i hr)).1.few
      _ ≤ k*k := by simpa [sum_const,nsmul_eq_mul] using Nat.mul_le_mul_right k (hcard i)
  obtain ⟨i,hi⟩ := low_degree (by omega : 0 < M) E hd
  have base := hstab i _ (Subset.refl (R i)) (hR i)
  refine ⟨i,R i,hR i,hcard i,fun A ha hb => (hstab i A ha hb).trans base.symm, ?_⟩
  intro r hr
  let bad := E i ∪ (univ.filter fun j => i ∈ E j) ∪ inactive r.1
  have hbad : bad.card < (univ : Finset (Fin M)).card := by
    have h1 := (card_union_le (E i) _).trans (Nat.add_le_add (hd i) hi)
    have h2 : bad.card ≤ k*k+k*k+k := card_union_le _ _ |>.trans (Nat.add_le_add h1 hr.few)
    rw [card_univ,Fintype.card_fin]
    rw [show 2*k*k = k*k+k*k by ring] at hM
    omega
  obtain ⟨j,_,hj⟩ := exists_mem_not_mem_of_card_lt_card hbad
  simp only [bad,mem_union,mem_filter,mem_univ,true_and,mem_inactive,not_or] at hj
  have cross (p q : Fin M) (he : q ∉ E p) : R p ⊆ rows k L q := by
    intro x hx
    exact mem_rows.mpr ⟨(mem_rows.mp (hR p hx)).1,fun hz =>
      he (mem_biUnion.mpr ⟨x,hx,mem_inactive.mpr hz⟩)⟩
  have eqi := hstab i (R i ∪ R j) subset_union_left
    (union_subset (hR i) (cross j i hj.1.2))
  have eqj := hstab j (R i ∪ R j) subset_union_right
    (union_subset (cross i j hj.1.1) (hR j))
  rw [base,← eqi,eqj]
  exact (hg _ (sep_rows k L j)).1 (lab L r)
    (mem_image_of_mem _ (mem_rows.mpr ⟨hr,hj.2⟩))

end Stable

