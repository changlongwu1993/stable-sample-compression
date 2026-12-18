import StableCompression.Basic

/-! An ordered ultrafilter construction of indiscernibles. The quantifier for
each key is a fresh copy of the same nonprincipal ultrafilter on ℕ. Omitting
unused keys or renaming the used ones in order does not change a finite test. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace Stable
namespace Indisc
variable {A : Type} [LinearOrder A]

def draw : List A → Ultrafilter (A → ℕ)
  | [] => pure (fun _ => 0)
  | a :: l => (hyperfilter ℕ).bind fun n =>
      (draw l).map fun f => Function.update f a n

lemma cons_ev (a : A) (l : List A) (P : (A → ℕ) → Prop) :
    (∀ᶠ f : A → ℕ in draw (a :: l), P f) ↔
    ∀ᶠ n in hyperfilter ℕ, ∀ᶠ f : A → ℕ in draw l, P (Function.update f a n) := by
  rw [draw]
  rfl

lemma large {l : List A} {a : A} (ha : a ∈ l) (n : ℕ) :
    ∀ᶠ f : A → ℕ in draw l, n < f a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [cons_ev]
    by_cases e : a = b
    · subst a
      filter_upwards [(eventually_gt_atTop n).filter_mono Nat.hyperfilter_le_atTop] with t ht
      simp [ht]
    · exact Eventually.of_forall fun t => (ih (List.mem_cons.mp ha |>.resolve_left e)).mono
        fun f hf => by simpa [Function.update_of_ne e] using hf

lemma ordered {l : List A} (hl : l.Pairwise (· < ·)) {a b : A}
    (ha : a ∈ l) (hb : b ∈ l) (h : a < b) :
    ∀ᶠ f : A → ℕ in draw l, f a < f b := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    obtain ⟨hc,hl⟩ := List.pairwise_cons.mp hl
    have eb : b ≠ c := by
      rintro rfl
      rcases List.mem_cons.mp ha with e|e
      · exact h.ne e
      · exact (not_lt_of_ge (hc a e).le) h
    have mb := (List.mem_cons.mp hb).resolve_left eb
    rw [cons_ev]
    refine Eventually.of_forall fun t => ?_
    rcases List.mem_cons.mp ha with rfl|ma
    · simpa [Function.update_of_ne eb] using large mb t
    · simpa [Function.update_of_ne eb, Function.update_of_ne (hc a ma).ne'] using ih hl ma mb

/-- Synchronize the two quantifier lists on just the keys used by a test. -/
lemma syncAux (n : ℕ) (l r : List A) (bound : l.length + r.length < n)
    (hl : l.Pairwise (· < ·)) (hr : r.Pairwise (· < ·))
    (R : A → A → Prop) (hs : ∀ a b, R a b → a ∈ l ∧ b ∈ r)
    (ho : ∀ a b c d, R a b → R c d → (a < c ↔ b < d))
    (P Q : (A → ℕ) → Prop)
    (hc : ∀ f g, (∀ a b, R a b → f a = g b) → (P f ↔ Q g)) :
    (∀ᶠ f : A → ℕ in draw l, P f) ↔ (∀ᶠ g in draw r, Q g) := by
  induction n generalizing l r R P Q with
  | zero => omega
  | succ n ih =>
  by_cases he : ∃ a b, R a b
  case neg =>
    have hn : ∀ f g, P f ↔ Q g := fun f g => hc f g fun a b hab => (he ⟨a,b,hab⟩).elim
    constructor
    · intro h; obtain ⟨f,hf⟩ := h.exists
      exact Eventually.of_forall fun g => (hn f g).mp hf
    · intro h; obtain ⟨g,hg⟩ := h.exists
      exact Eventually.of_forall fun f => (hn f g).mpr hg
  obtain ⟨x,y,hxy⟩ := he
  obtain _|⟨a,l⟩ := l
  · simpa using (hs x y hxy).1
  obtain _|⟨b,r⟩ := r
  · simpa using (hs x y hxy).2
  obtain ⟨ha,hl'⟩ := List.pairwise_cons.mp hl
  obtain ⟨hb,hr'⟩ := List.pairwise_cons.mp hr
  by_cases h₁ : ∃ d, R a d
  case neg =>
    rw [cons_ev]
    have heq (n : ℕ) := ih l (b::r) (by simp_all only [List.length_cons]; omega) hl' hr R (fun c d h =>
      ⟨(List.mem_cons.mp (hs c d h).1).resolve_left (by
        rintro rfl; exact h₁ ⟨d,h⟩), (hs c d h).2⟩) ho
      (fun f => P (Function.update f a n)) Q (fun f g h => hc _ _ fun c d hcd => by
        have e : c ≠ a := by rintro rfl; exact h₁ ⟨d,hcd⟩
        rw [Function.update_of_ne e]; exact h c d hcd)
    exact (eventually_congr (Eventually.of_forall heq)).trans eventually_const
  by_cases h₂ : ∃ c, R c b
  case neg =>
    rw [cons_ev b]
    have heq (n : ℕ) := ih (a::l) r (by simp_all only [List.length_cons]; omega) hl hr' R (fun c d h =>
      ⟨(hs c d h).1, (List.mem_cons.mp (hs c d h).2).resolve_left (by
        rintro rfl; exact h₂ ⟨c,h⟩)⟩) ho
      P (fun g => Q (Function.update g b n)) (fun f g h => hc _ _ fun c d hcd => by
        have e : d ≠ b := by rintro rfl; exact h₂ ⟨c,hcd⟩
        rw [Function.update_of_ne e]; exact h c d hcd)
    exact (eventually_congr (Eventually.of_forall fun n => (heq n).symm)).trans
      eventually_const |>.symm
  obtain ⟨d,had⟩ := h₁
  obtain ⟨c,hcb⟩ := h₂
  have hab : R a b := by
    rcases List.mem_cons.mp (hs a d had).2 with rfl|hd
    · exact had
    have hca := (ho c b a d hcb had).mpr (hb _ hd)
    rcases List.mem_cons.mp (hs c b hcb).1 with e|he
    · exact (hca.ne e).elim
    · exact (not_lt_of_ge (ha _ he).le hca).elim
  rw [cons_ev, cons_ev b]
  refine eventually_congr (Eventually.of_forall fun n => ?_)
  refine ih l r (by simp_all only [List.length_cons]; omega) hl' hr' (fun u v => R u v ∧ a < u)
    (fun u v huv => ⟨(List.mem_cons.mp (hs _ _ huv.1).1).resolve_left huv.2.ne',
      (List.mem_cons.mp (hs _ _ huv.1).2).resolve_left ((ho _ _ _ _ hab huv.1).mp huv.2).ne'⟩)
    (fun _ _ _ _ h h' => ho _ _ _ _ h.1 h'.1) _ _ ?_
  intro f g h
  apply hc
  intro u v huv
  rcases List.mem_cons.mp (hs u v huv).1 with rfl|hu
  · have hv : v = b := le_antisymm
      (le_of_not_gt fun hh => (lt_irrefl _) ((ho _ _ _ _ hab huv).mpr hh))
      (le_of_not_gt fun hh => (lt_irrefl _) ((ho _ _ _ _ huv hab).mpr hh))
    subst v; simp
  · have hlt := ha u hu
    rw [Function.update_of_ne hlt.ne', Function.update_of_ne ((ho _ _ _ _ hab huv).mp hlt).ne']
    exact h _ _ ⟨huv,hlt⟩


/-- Average over all sufficiently large finite sets of keys. -/
def law (A : Type) [LinearOrder A] : Ultrafilter (A → ℕ) :=
  (Ultrafilter.of (atTop : Filter (Finset A))).bind fun s => draw (s.sort (· ≤ ·))

lemma law_ev (P : (A → ℕ) → Prop) :
    (∀ᶠ f in law A, P f) ↔
    ∀ᶠ s : Finset A in Ultrafilter.of (atTop : Filter (Finset A)), ∀ᶠ f in draw (s.sort (· ≤ ·)), P f :=
  Iff.rfl

lemma increasing {a b : A} (h : a < b) :
    ∀ᶠ f : A → ℕ in law A, f a < f b := by
  rw [law_ev]
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ({a,b} : Finset A)] with s hs
  exact ordered (sort_sorted_lt s) (mem_sort _ |>.mpr (hs (by simp : a ∈ ({a,b} : Finset A))))
    (mem_sort _ |>.mpr (hs (by simp : b ∈ ({a,b} : Finset A)))) h

lemma invariant {B : Type} (T : Finset B) (u v : B → A)
    (h : ∀ a ∈ T, ∀ b ∈ T, (u a < u b ↔ v a < v b))
    (P Q : (A → ℕ) → Prop)
    (hc : ∀ f g, (∀ a ∈ T, f (u a) = g (v a)) → (P f ↔ Q g)) :
    (∀ᶠ f in law A, P f) ↔ (∀ᶠ f in law A, Q f) := by
  rw [law_ev,law_ev]
  apply eventually_congr
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop (T.image u ∪ T.image v)] with s hs
  let l := s.sort (· ≤ ·)
  refine syncAux (l.length+l.length+1) l l (by omega) (sort_sorted_lt s) (sort_sorted_lt s)
    (fun x y => ∃ a ∈ T, u a = x ∧ v a = y) ?_ ?_ P Q ?_
  · rintro _ _ ⟨a,ha,rfl,rfl⟩
    exact ⟨(mem_sort _).mpr (hs (mem_union_left _ (mem_image_of_mem _ ha))),
           (mem_sort _).mpr (hs (mem_union_right _ (mem_image_of_mem _ ha)))⟩
  · rintro _ _ _ _ ⟨a,ha,rfl,rfl⟩ ⟨b,hb,rfl,rfl⟩
    exact h a ha b hb
  · exact fun f g hfg => hc f g fun a ha => hfg _ _ ⟨a,ha,rfl,rfl⟩

end Indisc

abbrev Loc (M : ℕ) := Point M ℤ
abbrev Keys (M : ℕ) := Fin M ×ₗ ℤ

variable {M k : ℕ}

/-- The sequence of weak orders of the sample and query determines the prediction. -/
def Canonical (g : Rule (Loc M)) : Prop :=
  ∀ (S : Sample (Loc M)) (z : Loc M) (f : Loc M → Loc M),
    (∀ x ∈ insert z (S.image Prod.fst), ∀ y ∈ insert z (S.image Prod.fst), ∀ j,
      (x j < y j ↔ f x j < f y j)) →
    (g (send f S) (f z) ↔ g S z)

def encode (w : Keys M → ℕ) (x : Loc M) : Point M ℕ := fun j => w (toLex (j,x j))

def canon (g : Rule (Point M ℕ)) : Rule (Loc M) :=
  limitRule (Indisc.law (Keys M)) fun w => pull (encode w) g

lemma canon_good {g : Rule (Point M ℕ)} (h : Good k g) : Good k (canon g) := by
  intro S hs
  apply works_limit
  have aux : ∀ᶠ w : Keys M → ℕ in Indisc.law (Keys M),
      ∀ a ∈ S, ∀ b ∈ S, ∀ j, a.1 j < b.1 j → encode w a.1 j < encode w b.1 j := by
    refine (eventually_all_finset S).mpr fun a _ => (eventually_all_finset S).mpr fun b _ =>
      eventually_all.mpr fun j => ?_
    by_cases hh : a.1 j < b.1 j
    · exact (Indisc.increasing (a := toLex (j,a.1 j)) (b := toLex (j,b.1 j))
        (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,hh⟩))).mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ hx => (hh hx).elim
  exact aux.mono fun w hw => works_pull (encode w) (h _ (sep_send hs _ hw))

lemma canon_canonical (g : Rule (Point M ℕ)) : Canonical (canon g) := by
  intro S z f h
  let X := insert z (S.image Prod.fst)
  let T := X ×ˢ (univ : Finset (Fin M))
  let u (p : Loc M × Fin M) : Keys M := toLex (p.2, p.1 p.2)
  let v (p : Loc M × Fin M) : Keys M := toLex (p.2, f p.1 p.2)
  symm
  refine Indisc.invariant T u v ?_
    (fun w => g (send (encode w) S) (encode w z))
    (fun w => g (send (encode w) (send f S)) (encode w (f z))) ?_
  · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb
    simp only [u,v,Prod.Lex.toLex_lt_toLex]
    by_cases e : i = j
    · subst j; simp [h a (mem_product.mp ha).1 b (mem_product.mp hb).1 i]
    · simp [e]
  · intro w w' hw
    have same (x : Loc M) (hx : x ∈ X) : encode w x = encode w' (f x) := by
      funext j
      exact hw (x,j) (mem_product.mpr ⟨hx,mem_univ j⟩)
    have sm : send (encode w) S = send (encode w') (send f S) := by
      unfold send
      rw [image_image]
      apply image_congr
      intro a ha
      exact Prod.ext (same a.1 (mem_insert_of_mem (mem_image_of_mem _ ha))) rfl
    dsimp only
    rw [sm,same z (mem_insert_self _ _)]

end Stable

