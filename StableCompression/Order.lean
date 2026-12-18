import StableCompression.Ramsey

/-! Finite Ramsey extraction and comparison invariance. Each column of a
subgrid is specified by an increasing map. Packing columns into consecutive
blocks reduces the product assertion to ordinary finite Ramsey. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable

abbrev Loc (M : ℕ) := Point M ℤ

namespace FiniteOrder
variable {M q N b k : ℕ}

abbrev Columns (M q N : ℕ) := Fin M → Fin q → Fin N
def Increasing (e : Columns M q N) := ∀ j, StrictMono (e j)

def embed (e : Columns M q N) (x : Grid M q) : Grid M N := fun j => e j (x j)

abbrev Keys (M q : ℕ) := Lex (Fin M × Fin q)

def slots (M q : ℕ) : Fin (M*q) ≃o Keys M q :=
  Fintype.orderIsoFinOfCardEq _ (by simp [Keys,Fintype.card_lex])

def blocks (M q : ℕ) (Y : Finset (Fin N)) (h : Y.card = M*q) : Columns M q N :=
  fun j a => Y.orderEmbOfFin h ((slots M q).symm (toLex (j,a)))

lemma blocks_inc (Y : Finset (Fin N)) (h : Y.card = M*q) :
    Increasing (blocks M q Y h) := by
  intro j a b' ha
  unfold blocks
  exact (Y.orderEmbOfFin h).strictMono ((slots M q).symm.strictMono
    (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,ha⟩)))

lemma subblocks {Y : Finset (Fin N)} (hY : Y.card = M*b)
    (d : Columns M q b) (hd : Increasing d) :
    ∃ W ⊆ Y, ∃ hw : W.card = M*q,
      blocks M q W hw = fun j a => blocks M b Y hY j (d j a) := by
  let e : Keys M q → Fin N := fun x =>
    blocks M b Y hY (ofLex x).1 (d (ofLex x).1 (ofLex x).2)
  have inc : StrictMono e := by
    intro x y h
    apply (Y.orderEmbOfFin hY).strictMono
    apply (slots M b).symm.strictMono
    apply Prod.Lex.toLex_lt_toLex.mpr
    have hab := Prod.Lex.toLex_lt_toLex.mp
      (show toLex (ofLex x) < toLex (ofLex y) from h)
    rcases hab with hh | ⟨he,hv⟩
    · exact Or.inl hh
    · refine Or.inr ⟨he,?_⟩
      change d (ofLex x).1 (ofLex x).2 < d (ofLex y).1 (ofLex y).2
      rw [he]
      exact hd _ hv
  let t := e ∘ (slots M q)
  have ht : StrictMono t := inc.comp (slots M q).strictMono
  let W := univ.image t
  have hw : W.card = M*q := by
    unfold W
    rw [card_image_of_injective _ ht.injective,card_univ,Fintype.card_fin]
  have hwY : W ⊆ Y := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact Y.orderEmbOfFin_mem hY _
  have et : t = W.orderEmbOfFin hw := orderEmbOfFin_unique hw
    (fun u => mem_image_of_mem _ (mem_univ u)) ht
  refine ⟨W,hwY,hw,?_⟩
  funext j a
  change W.orderEmbOfFin hw ((slots M q).symm (toLex (j,a))) = _
  rw [← et]
  simp only [t,Function.comp_apply,OrderIso.apply_symm_apply]
  rfl

theorem product_ramsey {C : Type} [Fintype C] [Inhabited C] {c : ℕ}
    (hc : Fintype.card C ≤ c) (hN : Ramsey.number (M*q) (M*b) c ≤ N)
    (χ : Columns M q N → C) :
    ∃ Y : Columns M b N, Increasing Y ∧
      ∀ d d' : Columns M q b, Increasing d → Increasing d' →
      χ (fun j a => Y j (d j a)) = χ (fun j a => Y j (d' j a)) := by
  let col (W : Finset (Fin N)) := if h : W.card = M*q then χ (blocks M q W h) else default
  obtain ⟨Y,_,hY,mono⟩ := Ramsey.number_spec (M*q) (M*b) c (univ : Finset (Fin N))
    (by simpa using hN) hc col
  refine ⟨blocks M b Y hY, blocks_inc _ _, ?_⟩
  intro d d' hd hd'
  obtain ⟨U,hU,hu,hdu⟩ := subblocks hY d hd
  obtain ⟨V,hV,hv,hdv⟩ := subblocks hY d' hd'
  have eq := mono U hU hu V hV hv
  simpa only [col,dif_pos hu,dif_pos hv,hdu,hdv] using eq

/-- Three states at each location. Only the values for separated sets are needed. -/
abbrev Table (M q : ℕ) := (Grid M q → Option Bool) → Grid M q → Bool

def colors (M q : ℕ) := 2 ^ (q^M * 3^(q^M))

def cutoff (M q : ℕ) := Ramsey.number (M*q) (M*(2*q)) (colors M q)

lemma count_tables (M q : ℕ) : Fintype.card (Table M q) = colors M q := by
  simp only [Table,Grid,Point,colors,Fintype.card_fun,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fin,pow_mul]

def decode (w : Grid M q → Option Bool) : Sample (Grid M q) :=
  univ.filter fun a => w a.1 = some a.2

lemma represent {S : Sample (Grid M q)} (h : Sep S) :
    ∃ w, decode w = S := by
  obtain ⟨j,hj⟩ := h
  let w (x : Grid M q) := if (x,true) ∈ S then some true else
    if (x,false) ∈ S then some false else none
  refine ⟨w,?_⟩
  ext ⟨x,b⟩
  have ne (ht : (x,true) ∈ S) (hf : (x,false) ∈ S) : False :=
    (lt_irrefl (x j)) (hj _ hf _ ht rfl rfl)
  cases b <;> by_cases ht : (x,true) ∈ S
  · simpa [decode,w,ht] using (show (x,false) ∉ S from ne ht)
  · by_cases hf : (x,false) ∈ S <;> simp [decode,w,ht,hf]
  · simp [decode,w,ht]
  · by_cases hf : (x,false) ∈ S <;> simp [decode,w,ht,hf]

def paint (g : Rule (Grid M N)) (e : Columns M q N) : Table M q :=
  fun w x => decide (pull (embed e) g (decode w) x)

def diagram {X : Type} (S : Sample X) (z : X) [DecidableEq X] :=
  insert z (S.image Prod.fst)

def Agree {X : Type} {D E : Type} [LinearOrder D] [LinearOrder E] (P : Finset X)
    (u : X → Point M D) (v : X → Point M E) :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ j, (u x j < u y j ↔ v x j < v y j)

lemma Agree.symm {X D E : Type} [LinearOrder D] [LinearOrder E] {P : Finset X}
    {u : X → Point M D} {v : X → Point M E} (h : Agree P u v) : Agree P v u :=
  fun x hx y hy j => (h x hx y hy j).symm

/-- Synchronize two coordinatewise embeddings by adding a nondecreasing offset. -/
def sync {X : Type} (P : Finset X) (u v : X → Grid M q) : Columns M q (2*q) :=
  fun j a =>
    let T := P.filter fun x => u x j ≤ a
    ⟨a.val + T.sup (fun x => (v x j).val), by
      have ha := a.isLt
      have hh : T.sup (fun x => (v x j).val) ≤ q-1 :=
        Finset.sup_le (fun x _ => by have := (v x j).isLt; omega)
      omega⟩

lemma sync_inc {X : Type} (P : Finset X) (u v : X → Grid M q) :
    Increasing (sync P u v) := by
  intro j a b hab
  apply Fin.mk_lt_mk.mpr
  apply Nat.add_lt_add_of_lt_of_le hab
  apply Finset.sup_mono
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hab.le⟩

lemma sync_at {X : Type} {P : Finset X} {u v : X → Grid M q} (h : Agree P u v)
    (x : X) (hx : x ∈ P) (j : Fin M) :
    (sync P u v j (u x j)).val = (u x j).val + (v x j).val := by
  apply congrArg (Nat.add (u x j).val)
  apply le_antisymm
  · apply Finset.sup_le
    intro y hy
    have hh := mem_filter.mp hy
    exact show v y j ≤ v x j from le_of_not_gt fun e =>
      (not_lt_of_ge hh.2) ((h x hx y hh.1 j).mpr e)
  · exact Finset.le_sup (f := fun y => (v y j).val)
      (mem_filter.mpr ⟨hx,show u x j ≤ u x j from le_rfl⟩)

def Coherent (g : Rule (Grid M q)) : Prop :=
  ∀ {X : Type} [DecidableEq X] (S : Sample X) (z : X) (u v : X → Grid M q),
    Agree (diagram S z) u v → Sep (send u S) → Sep (send v S) →
    (pull u g S z ↔ pull v g S z)

lemma nested {X Y Z : Type} [DecidableEq Y] [DecidableEq Z] (f : X → Y) (h : Y → Z)
    (g : Rule Z) : pull f (pull h g) = pull (h ∘ f) g := by
  funext S z
  simp only [pull, send,image_image,Function.comp_apply,Function.comp_def]

lemma pull_eq {X Y : Type} [DecidableEq X] [DecidableEq Y] {S : Sample X} {z : X}
    (g : Rule Y) {u v : X → Y} (he : ∀ x ∈ diagram S z, u x = v x) :
    pull u g S z = pull v g S z := by
  have hS : send u S = send v S := by
    apply image_congr
    intro a ha
    exact Prod.ext (he a.1 (mem_insert_of_mem (mem_image_of_mem _ ha))) rfl
  unfold pull
  rw [hS,he z (mem_insert_self _ _)]

/-- The homogeneous product gives a single learner on the q-grid. -/
theorem reduction (hN : cutoff M q ≤ N) {g : Rule (Grid M N)} (hg : Good k g) :
    ∃ A : Rule (Grid M q), Good k A ∧ Coherent A := by
  obtain ⟨Y,hY,mono⟩ := product_ramsey (count_tables M q).le hN (paint g)
  let lo : Columns M q (2*q) := fun _ i => ⟨i.val, by omega⟩
  have hlo : Increasing lo := fun _ _ _ h => h
  let e : Columns M q N := fun j a => Y j (lo j a)
  let A := pull (embed e) g
  have eq (d : Columns M q (2*q)) (hd : Increasing d) (T : Sample (Grid M q))
      (hT : Sep T) (z : Grid M q) :
      A T z = pull (embed (fun j a => Y j (d j a))) g T z := by
    obtain ⟨w,rfl⟩ := represent hT
    have he := congrFun (congrFun (mono lo d hlo hd) w) z
    exact propext (by simpa only [paint,decide_eq_decide] using he)
  refine ⟨A,?_,?_⟩
  · intro S hs
    apply works_pull
    apply hg
    exact sep_send hs _ (fun a _ b _ j hab => hY j (hlo j hab))
  · intro X _ S z u v h hu hv
    let P := diagram S z
    let d := sync P u v
    let d' := sync P v u
    have e1 := eq d (sync_inc _ _ _) (send u S) hu (u z)
    have e2 := eq d' (sync_inc _ _ _) (send v S) hv (v z)
    let U : Columns M q N := fun j a => Y j (d j a)
    let V : Columns M q N := fun j a => Y j (d' j a)
    have together : pull u (pull (embed U) g) S z = pull v (pull (embed V) g) S z := by
      rw [nested,nested]
      apply pull_eq
      intro x hx
      funext j
      apply congrArg (Y j)
      apply Fin.ext
      exact (sync_at h x hx j).trans ((Nat.add_comm _ _).trans (sync_at h.symm x hx j).symm)
    exact Iff.of_eq (e1.trans (together.trans e2.symm))

end FiniteOrder
end Stable
