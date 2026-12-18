import StableCompression.Dimension

/-! Labeled compression, the link between grid separation and realizability,
and the counting obstruction for pure unlabeled compression. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable
variable {M N d k : ℕ} {X : Type}

def locations (S : Sample X) := S.image Prod.fst

def Pure (M N k : ℕ) : Prop :=
  ∃ dec : Finset (Grid M N) → Grid M N → Prop,
    ∀ S : Sample (Grid M N), Sep S →
      ∃ Z ⊆ locations S, Z.card ≤ k ∧ Fits S (dec Z)

def ProperOne (M N : ℕ) : Prop :=
  ∃ dec : Fin M → Sample (Grid M N) → Grid M N → Prop,
    (∀ j K, ∃ t ≤ N, dec j K = threshold j t) ∧
    ∀ S : Sample (Grid M N), Sep S →
      ∃ j, ∃ K ⊆ S, K.card ≤ 1 ∧ Fits S (dec j K)

def atNeg (j : Fin M) (x : Grid M N) := threshold (N := N) j ((x j).val+1)

lemma max_neg {S : Sample (Grid M N)} (hs : Sep S) :
    (∀ a ∈ S, a.2 = true) ∨
      ∃ j, ∃ x, (x,false) ∈ S ∧ Fits S (atNeg j x) := by
  obtain ⟨j,hj⟩ := hs
  by_cases h : ∀ a ∈ S, a.2 = true
  · exact .inl h
  right
  push_neg at h
  obtain ⟨a,ha,hf⟩ := h
  let A := S.filter (fun a => a.2 = false)
  have hn : A.Nonempty := ⟨a,mem_filter.mpr ⟨ha,by simpa using hf⟩⟩
  obtain ⟨⟨x,b⟩,hx,hmax⟩ := A.exists_max_image (fun a => (a.1 j).val) hn
  have he : b = false := (mem_filter.mp hx).2
  subst b
  have hx' := (mem_filter.mp hx).1
  refine ⟨j,x,hx',?_⟩
  rintro ⟨y,b⟩ hy
  cases b
  · have e : (y j).val ≤ (x j).val := hmax (y,false) (mem_filter.mpr ⟨hy,rfl⟩)
    simp [atNeg,threshold, Nat.lt_succ_of_le e]
  · exact ⟨fun _ => rfl,fun _ => hj _ hx' _ hy rfl rfl⟩

theorem proper_one (M N : ℕ) : ProperOne M N := by
  let cut (j : Fin M) (K : Sample (Grid M N)) := K.sup (fun a => (a.1 j).val + 1)
  refine ⟨fun j K => threshold j (cut j K),fun j K =>
    ⟨_,Finset.sup_le (fun a _ => (a.1 j).isLt),rfl⟩,?_⟩
  intro S hs
  rcases max_neg hs with h|⟨j,x,hx,h⟩
  · exact ⟨hs.choose,∅,empty_subset _,by simp,fun a ha => by simp [threshold,cut,h a ha]⟩
  · refine ⟨j,{(x,false)},singleton_subset_iff.mpr hx,by simp,?_⟩
    simpa [atNeg,cut] using h

theorem sep_iff (S : Sample (Grid M N)) :
    Sep S ↔ ∃ j, ∃ t ≤ N, Fits S (threshold j t) := by
  constructor
  · intro hs
    obtain ⟨dec,prop,h⟩ := proper_one M N
    obtain ⟨j,K,_,_,hf⟩ := h S hs
    obtain ⟨t,ht,e⟩ := prop j K
    exact ⟨j,t,ht,e ▸ hf⟩
  · rintro ⟨j,t,_,h⟩
    refine ⟨j,fun a ha b hb hn hp => ?_⟩
    have h₁ : ¬t ≤ (a.1 j).val := fun e => Bool.false_ne_true (hn.symm.trans ((h a ha).mp e))
    exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge h₁) ((h b hb).mpr hp)

lemma shatter_injective {x : Fin d → Grid M N}
    (h : ∀ S : Sub d, ∃ j, ∃ t ≤ N, ∀ p, threshold j t (x p) ↔ p ∈ S) :
    Function.Injective x := by
  intro p q e
  obtain ⟨j,t,_,hf⟩ := h {q}
  exact mem_singleton.mp ((hf p).mp (by rw [e]; exact (hf q).mpr (mem_singleton_self _)))

/-- On a shattered d-set, every subset must occur as an unlabeled record. -/
theorem pure_lower (hs : Shatters M N d) (hu : Pure M N k) : d ≤ k := by
  obtain ⟨x,hx⟩ := hs
  let U := univ.image x
  have hu' : U.card = d := by
    simp [U,card_image_of_injective _ (shatter_injective hx)]
  obtain ⟨dec,hd⟩ := hu
  let graph (A : Sub d) := univ.image fun i => (x i,decide (i ∈ A))
  have ex (A : Sub d) : ∃ Z : ↥(U.powerset), Z.val.card ≤ k ∧
      ∀ i, dec Z.val (x i) ↔ i ∈ A := by
    obtain ⟨j,t,ht,hfit⟩ := hx A
    have hsep : Sep (graph A) := by
      apply (sep_iff _).mpr
      refine ⟨j,t,ht,fun a ha => ?_⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      simpa using hfit i
    obtain ⟨Z,hZ,hc,hf⟩ := hd _ hsep
    have hl : locations (graph A) = U := by
      ext y; simp only [locations,graph,U,image_image,Function.comp_def,mem_image]
    rw [hl] at hZ
    refine ⟨⟨Z,mem_powerset.mpr hZ⟩,hc,fun i => ?_⟩
    simpa using hf _ (mem_image_of_mem (fun i => (x i,decide (i ∈ A))) (mem_univ i))
  choose c hc hf using ex
  have hi : Function.Injective c := by
    intro A B e
    ext i
    rw [← hf A,← hf B,e]
  have eq : Fintype.card (Sub d) = Fintype.card ↥(U.powerset) := by
    rw [Fintype.card_coe,card_powerset,hu']; simp [Sub,Fintype.card_finset]
  obtain ⟨A,hA⟩ := (Fintype.bijective_iff_injective_and_card c).mpr ⟨hi,eq⟩ |>.2
    ⟨U,mem_powerset.mpr (Subset.refl _)⟩
  have ha := hc A
  rw [hA] at ha
  exact hu' ▸ (show U.card ≤ k from ha)
end Stable
