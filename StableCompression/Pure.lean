import StableCompression.Packet
import StableCompression.Schemes

/-! Pure unlabeled compression. The decoder receives only a finite set of points.
The coordinate table is fixed before the sample is chosen. -/
open Finset
open scoped Classical
noncomputable section
namespace Stable
namespace Coding
variable {M N d q : ℕ}

def row (a x : Grid M N) (j : Fin M) := decide (atNeg j a x)

lemma fit_loc {X : Type} {S : Sample X} {p p' : X → Prop} (h : Fits S p) (h' : Fits S p')
    {x : X} (hx : x ∈ locations S) : p x ↔ p' x := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact (h a ha).trans (h' a ha).symm

lemma loc_iff {X : Type} {S : Sample X} {x : X} :
    x ∈ locations S ↔ ∃ a ∈ S, a.1 = x := mem_image

lemma sub_insert' {X : Type} [LinearOrder X] {a : X} {U Z : Finset X}
    (ha : a ∈ U) (hz : Z ⊆ U) : insert a Z ⊆ U := insert_subset ha hz

section Ordered
variable [LinearOrder (Grid M N)]

def alternating (V : Finset (Grid M N)) : Prop :=
  ∃ j, ∃ t ≤ N, ∀ x ∈ V, threshold j t x ↔ parity V x

def decoder (d : ℕ) (f : Key (slots d) M → Fin M) (V : Finset (Grid M N)) (x : Grid M N) :=
  if alternating V then parity V x else
    ∃ (a : Grid M N) (p : Fin (slots d) → Grid M N),
      Frame (d+1) V a p ∧ atNeg (f (fun i => row a (p i))) a x

lemma read_frame {V : Finset (Grid M N)} {a : Grid M N} {p : Fin (slots d) → Grid M N}
    (f : Key (slots d) M → Fin M) (h : ¬ alternating V) (hp : Frame (d+1) V a p) :
    decoder d f V = atNeg (f (fun i => row a (p i))) a := by
  funext x
  apply propext
  simp only [decoder,if_neg h]
  constructor
  · rintro ⟨a',p',h',ha⟩
    obtain ⟨rfl,rfl⟩ := frame_unique hp h'
    exact ha
  · exact fun hx => ⟨a,p,hp,hx⟩

lemma changes_anchor {S : Sample (Grid M N)} {Z : Finset (Grid M N)}
    (hs : Sep S) (hz : Z ⊆ locations S) (hp : Fits S (parity Z)) (hc : 2 ≤ Z.card) :
    ∃ j, ∃ a, (a,false) ∈ S ∧ Fits S (atNeg j a) := by
  rcases max_neg hs with h|h
  · have hn : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨a,_⟩ := hn
    obtain ⟨z,hi,he⟩ := ordered Z a
    have hi' : 1 < Z.card := hc
    have hm := hi.mem 1 hi'
    have hr := hi.rank hi'
    rw [he] at hm hr
    obtain ⟨b,hb,hb'⟩ := loc_iff.mp (hz hm)
    have hy := (hp b hb).mpr (h b hb)
    rw [hb',parity,hr] at hy
    contradiction
  · exact h

lemma many {S : Sample (Grid M N)} {Z : Finset (Grid M N)}
    (hv : VCExact M N d) (f : Key (slots d) M → Fin M)
    (hf : ∀ a, Function.Injective (keys a) → ∀ j, ∃ w, f (keys a w) = j)
    (hs : Sep S) (hz : Z ⊆ locations S) (hp : Fits S (parity Z))
    (hc : 80*(d+1) < Z.card) :
    ∃ V ⊆ locations S, V.card ≤ 80*(d+1) ∧ Fits S (decoder d f V) := by
  obtain ⟨j,a,ha,hj⟩ := changes_anchor hs hz hp (by omega)
  let n := 3*(d+1)+2*slots d
  have hlen : 2*n+1 < Z.card := by unfold n slots; omega
  obtain ⟨b,δ,y,start,hδ,hb,hb',hy,hy'⟩ := window a hlen
  have missing : ∃ W : Sub (d+1), ¬ ∃ l, ∃ t ≤ N, ∀ i : Fin (d+1),
      threshold l t (center y i) ↔ i ∈ W := by
    by_contra h
    have hsh : Shatters M N (d+1) :=
      ⟨center y,fun W => by by_contra h'; exact h ⟨W,h'⟩⟩
    exact Nat.not_succ_le_self _ (hv.2 _ hsh)
  obtain ⟨W,hW⟩ := missing
  let A : Pairs (slots d) M := fun i c => row a (endpoint (d+1) y i c)
  have cmp (i : Fin (slots d)) (c : Bool) :
      A i c j = true ↔ (start+(3*(d+1)+2*i.val+c.toNat)+1)%2 = 1 := by
    have hi : 3*(d+1)+2*i.val+c.toNat < n := by
      have := c.toNat_le
      unfold n; omega
    obtain ⟨hm,_,_,hr⟩ := hy' _ hi
    simp only [A,row,decide_eq_true_eq,endpoint]
    rw [fit_loc hj hp (hz hm),parity,hr]
  have inj : Function.Injective (keys A) := by
    intro w w' hw
    funext i
    have he : A i (w i) j = A i (w' i) j := congrFun (congrFun hw i) j
    have eq := (cmp i (w i)).symm.trans ((iff_of_eq (congrArg (· = true) he)).trans (cmp i (w' i)))
    cases e : w i <;> cases e' : w' i <;> simp [e,e'] at eq ⊢ <;> omega
  obtain ⟨w,hw⟩ := hf A inj j
  obtain ⟨V,hV,hc',hframe,hcens⟩ := packet hδ hb hb' hy
    (fun i hi => ⟨(hy' i hi).1,(hy' i hi).2.1,(hy' i hi).2.2.1⟩) W w (by omega)
  have no : ¬ alternating V := by
    rintro ⟨l,t,ht,h⟩
    exact hW ⟨l,t,ht,fun i => (h _ (hcens i).1).trans (hcens i).2⟩
  have ha' : a ∈ locations S := loc_iff.mpr ⟨_,ha,rfl⟩
  refine ⟨V,Subset.trans hV (sub_insert' ha' hz),by unfold slots at hc'; omega,?_⟩
  rw [read_frame f no hframe]
  change Fits S (atNeg (f (keys A w)) a)
  rw [hw]
  exact hj

theorem ordered_upper (hv : VCExact M N d) (hm : 0 < M) (hM : M ≤ 2^d) :
    Pure M N (80*(d+1)) := by
  obtain ⟨f,hf⟩ := coordinate_table hm hM
  refine ⟨decoder d f,fun S hs => ?_⟩
  obtain ⟨j,t,ht,h⟩ := (sep_iff _).mp hs
  obtain ⟨Z,hz,he⟩ := marks (locations S) (threshold j t)
  have hp : Fits S (parity Z) := fun a ha =>
    (he _ (loc_iff.mpr ⟨_,ha,rfl⟩)).symm.trans (h a ha)
  by_cases hc : Z.card ≤ 80*(d+1)
  · have hok : alternating Z := ⟨j,t,ht,fun x hx => he x (hz hx)⟩
    exact ⟨Z,hz,hc,fun a ha => by simpa only [decoder,if_pos hok] using hp _ ha⟩
  · exact many hv f hf hs hz hp (lt_of_not_ge hc)
end Ordered
end Coding

theorem pure_upper {M N d : ℕ} (hv : VCExact M N d) (hm : 0 < M) (hM : M ≤ 2^d) :
    Pure M N (80*(d+1)) := by
  letI : LinearOrder (Grid M N) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact Coding.ordered_upper hv hm hM
end Stable
