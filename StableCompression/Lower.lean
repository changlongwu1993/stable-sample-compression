import StableCompression.Window

/-! Move a query repeatedly towards the middle, where the two labels
are indistinguishable from order comparisons. Then flip one active
coordinate of the final block at a time. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable

variable {M k : ℕ} {L H t : ℤ} {R : Finset (Row M)} {i j : Fin M}
  {v : Loc M} {g : Rule (Loc M)}

lemma change_query (hg : Canonical g) (S : Sample (Loc M)) (x : Loc M)
    (j : Fin M) (a b : ℤ)
    (h : ∀ y ∈ S.image Prod.fst, (y j < a ∧ y j < b) ∨ (a < y j ∧ b < y j)) :
    g S (Function.update x j a) ↔ g S (Function.update x j b) := by
  let z := Function.update x j b
  let z' := Function.update x j a
  let f := fun u : Loc M => if u = z then z' else u
  have fix (y : Loc M) (hy : y ∈ S.image Prod.fst) : f y = y := by
    apply if_neg
    intro e
    have he : y j = b := by rw [e]; exact Function.update_self _ _ _
    have := h y hy
    omega
  have fs : send f S = S := by
    unfold send
    refine (image_congr (g := id) ?_).trans image_id
    intro y hy
    exact Prod.ext (fix _ (mem_image_of_mem _ hy)) rfl
  have fz : f z = z' := if_pos rfl
  have eq := hg S z f (by
    intro u hu w hw l
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hw with e|hw
    · subst w; simp
    · rw [fix _ hw,fz]
      by_cases e : l = j
      · subst l; have := h w hw
        simp only [z,z',Function.update_self]
        omega
      · simp [z,z',Function.update_of_ne e]
    · subst w
      rw [fix _ hu,fz]
      by_cases e : l = j
      · subst l; have := h u hu
        simp only [z,z',Function.update_self]
        omega
      · simp [z,z',Function.update_of_ne e]
    · rw [fix _ hu,fix _ hw])
  rw [fs,fz] at eq
  exact eq

lemma Fixed.middle (h : Fixed g k L i R) (hg : Canonical g)
    (x : Loc M) (j : Fin M) {p : ℤ} (hp : L < p) (hu : p < 2*L) :
    g (data L R) (Function.update x j (entry L false p)) ↔
    g (data L R) (Function.update x j (entry L true p)) := by
  apply change_query hg
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  have := (mem_rows.mp (h.sub hr)).1.bound j
  simp only [lab,loc,entry,Bool.false_eq_true,if_false,if_true]
  split_ifs <;> omega

lemma Fixed.flip (h : Fixed g k L i R) (hg : Canonical g)
    (hs : Band L H t R) (hv : Motion H t R v) (hj : 0 < v j)
    (x : Loc M) (hx : ∀ l, l ≠ j → Pinned L t (x l)) :
    g (data L R) (Function.update x j (entry L false t)) ↔
    g (data L R) (Function.update x j (entry L true t)) := by
  suffices aux : ∀ n : ℕ, ∀ p : ℤ, t ≤ p → p < 2*L → L < p + n →
      (g (data L R) (Function.update x j (entry L false p)) ↔
       g (data L R) (Function.update x j (entry L true p))) by
    have := hs.big
    have := hs.hp
    have := hs.tp
    exact aux (L+1).toNat t le_rfl (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro p _ hu hb
    exact h.middle hg x j (by omega) hu
  | succ n ih =>
    intro p hp hu hb
    by_cases he : L < p
    · exact h.middle hg x j he hu
    have := hv.bound j
    have := hs.big
    have := hs.tp
    have next := ih (p+v j) (by omega) (by omega) (by omega)
    exact (h.step hg hs hv hj x hx false hp (by omega)).symm.trans
      (next.trans (h.step hg hs hv hj x hx true hp (by omega)))

def finalLevels (B : Finset (Fin M)) (t : ℤ) : Loc M :=
  fun j => if j ∈ B then 0 else t

lemma final_valid {B : Finset (Fin M)} (hc : B.card ≤ k)
    (ht : 1 ≤ t) (hb : t ≤ span M k) :
    Admissible (budget M k) k (finalLevels B t) := by
  constructor
  · intro j; unfold finalLevels; split <;> omega
  · calc
      _ ≤ ∑ _j : Fin M, (span M k : ℤ) := by
        apply sum_le_sum
        intro j _
        unfold finalLevels
        split <;> omega
      _ ≤ budget M k := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        unfold budget
        omega
  · have he : inactive (finalLevels B t) = B := by
      ext j
      rw [mem_inactive]
      simp [finalLevels,show t ≠ 0 by omega]
    rwa [he]

lemma final_eq (h : Fixed g k L i R) (hg : Canonical g)
    (hs : Band L H t R) {B : Finset (Fin M)}
    (flex : ∀ j ∉ B, ∃ v, Motion H t R v ∧ 0 < v j) :
    g (data L R) (loc L (finalLevels B t,false)) ↔
    g (data L R) (loc L (finalLevels B t,true)) := by
  let mix (A : Finset (Fin M)) : Loc M := fun j =>
    if j ∈ B then -1 else entry L (decide (j ∈ A)) t
  have ht := hs.tp
  have nz : t ≠ 0 := by omega
  have pinned (A : Finset (Fin M)) (j : Fin M) : Pinned L t (mix A j) := by
    simp only [mix, Pinned, entry, if_neg nz]
    split_ifs <;> simp
  have chain (A : Finset (Fin M)) :
      g (data L R) (mix ∅) ↔ g (data L R) (mix A) := by
    induction A using Finset.induction_on with
    | empty => rfl
    | @insert j A hj ih =>
      apply ih.trans
      have away (l : Fin M) (hl : l ≠ j) : mix (insert j A) l = mix A l := by
        simp [mix,hl]
      by_cases e : j ∈ B
      · have he : mix (insert j A) = mix A := by
          funext l
          by_cases eq : l = j
          · subst l; simp [mix,e]
          · exact away l eq
        rw [he]
      obtain ⟨w,hw,hj'⟩ := flex j e
      have flip := h.flip hg hs hw hj' (mix A) (fun l _ => pinned A l)
      have lo : Function.update (mix A) j (entry L false t) = mix A := by
        funext l
        by_cases eq : l = j
        · subst l; simp [mix,hj,e]
        · simp [Function.update_of_ne eq]
      have hi : Function.update (mix A) j (entry L true t) = mix (insert j A) := by
        funext l
        by_cases eq : l = j
        · subst l; simp [mix,e]
        · rw [Function.update_of_ne eq,away l eq]
      rwa [lo,hi] at flip
  have lhs : loc L (finalLevels B t,false) = mix ∅ := by
    funext j; by_cases e : j ∈ B <;> simp [loc,finalLevels,mix,e,entry]
  have rhs : loc L (finalLevels B t,true) = mix univ := by
    funext j; by_cases e : j ∈ B <;> simp [loc,finalLevels,mix,e,entry]
  rw [lhs,rhs]
  exact chain univ

/-- A canonical rule cannot work even just at the M encoded samples. -/
theorem local_lower (hM : 2*k*k+k < M)
    (hg : ∀ i, Works k g (data (budget M k) (rows k (budget M k) i)))
    (ho : Canonical g) : False := by
  let L := budget M k
  obtain ⟨i,R,hR,hc,hstab,hfit⟩ := overlap hM L hg
  obtain ⟨t,ht,hb,hgap⟩ := empty_band R hc (fun r => r.1)
  have hs : Band L (width M k) t R :=
    ⟨width_pos M k,ht,by unfold L; have := budget_large M k; omega,hgap⟩
  obtain ⟨B,hB,hflex⟩ := flexible R hc (mask t)
  have hvalid := final_valid hB ht hb
  have eq := final_eq (B := B) (k := k) (i := i) (g := g) ⟨hR,hstab⟩ ho hs (by
    intro j hj
    obtain ⟨v,hj',hv,hker⟩ := hflex j hj
    exact ⟨v,⟨hv,hker⟩,hj'⟩)
  have pos := (hfit (finalLevels B t,true) hvalid).mpr rfl
  exact Bool.false_ne_true ((hfit (finalLevels B t,false) hvalid).mp (eq.mpr pos))

theorem integer_lower (hM : 2*k*k+k < M) (hg : Good k g) (ho : Canonical g) : False :=
  local_lower hM (fun i => hg _ (sep_rows _ _ i)) ho

def gridCutoff (M k : ℕ) := FiniteOrder.cutoff M (side (budget M k))

theorem grid_lower_at (hM : 2*k*k+k < M) {N : ℕ} (hN : gridCutoff M k ≤ N)
    (f : Rule (Grid M N)) (hf : Good k f) : False := by
  obtain ⟨A,hA,hc⟩ := FiniteOrder.reduction (q := side (budget M k)) hN hf
  have hL : 2 ≤ budget M k := by
    unfold budget
    have hw : (0 : ℤ) ≤ width M k := Int.natCast_nonneg _
    have hmul : (0 : ℤ) ≤ (M:ℤ)*span M k := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  exact local_lower hM (FiniteOrder.works_rows hL hA hc) (FiniteOrder.canonical A)

theorem grid_lower (hM : 2*k*k+k < M) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ g : Rule (Grid M N), ¬ Good k g :=
  ⟨gridCutoff M k,fun _ hN => grid_lower_at hM hN⟩

end Stable
