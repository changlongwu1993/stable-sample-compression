import Paper

/-!
Further correspondences between the exposition and the formal results.
The main theorem statements with the paper's cutoffs are Paper.separation_at
and Paper.grid_at. All compression sizes are natural numbers.
-/
open Finset
open scoped Classical
noncomputable section
namespace Alignment
variable {M N k d : ℕ}

/-- Cross-containment applies to two supports of the same rule. -/
theorem cross {Y : Type} {g : Stable.Rule Y} {S T K J : Stable.Sample Y}
    (hK : K ⊆ S) (hJ : J ⊆ T) (hs : Stable.Supports g S K) (ht : Stable.Supports g T J)
    (kst : K ⊆ T) (jts : J ⊆ S) :
    g S = g (K ∪ J) ∧ g (K ∪ J) = g T :=
  ⟨(hs _ subset_union_left (union_subset hK jts)).symm,
    ht _ subset_union_right (union_subset kst hJ)⟩

/-- Encoder/decoder version of proper stability. Properness is required
on the induced predictor for every realizable sample. -/
def ProperScheme (M N k : ℕ) (A : Type) : Prop :=
  ∃ (K : Paper.Data M N → Paper.Data M N) (m : Paper.Data M N → A)
    (D : Paper.Data M N → A → Paper.Prediction M N),
    ∀ S, Paper.Realizable S → K S ⊆ S ∧ (K S).card ≤ k ∧
      Paper.fits S (D (K S) (m S)) ∧ Paper.H (D (K S) (m S)) ∧
      ∀ U, K S ⊆ U → U ⊆ S → D (K U) (m U) = D (K S) (m S)

theorem proper_iff (A : Type) [Nonempty A] :
    ProperScheme M N k A ↔ Paper.ProperStable M N k := by
  constructor
  · rintro ⟨K,m,D,h⟩
    refine ⟨fun S => D (K S) (m S), ?_, fun S hs => (h S hs).2.2.2.1⟩
    intro S hs
    obtain ⟨hsu,hc,hfit,_,hst⟩ := h S hs
    exact ⟨hfit,K S,hsu,hc,hst⟩
  · rintro ⟨g,hg,hp⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    have get (S : Paper.Data M N) :
        ∃ K ⊆ S, K.card ≤ k ∧
          (Paper.Realizable S → ∀ U, K ⊆ U → U ⊆ S → g U = g S) := by
      by_cases hs : Paper.Realizable S
      · obtain ⟨K,hsub,hc,h⟩ := (hg S hs).2
        exact ⟨K,hsub,hc,fun _ => h⟩
      · exact ⟨∅,empty_subset _,by simp,fun h => (hs h).elim⟩
    choose K hsub hc h using get
    have same (S) (hs : Paper.Realizable (M := M) (N := N) S) :
        g (K S) = g S := h S hs _ (Subset.refl _) (hsub S)
    refine ⟨K,fun _ => a,fun U _ => g U,?_⟩
    intro S hs
    refine ⟨hsub S,hc S,?_,?_,?_⟩
    · dsimp only
      rw [same S hs]
      exact (hg S hs).1
    · dsimp only
      rw [same S hs]
      exact hp S hs
    · intro U hk hu
      have hu' : Paper.Realizable U := by
        obtain ⟨j,t,ht,hf⟩ := hs
        exact ⟨j,t,ht,fun b hb => hf b (hu hb)⟩
      dsimp only
      rw [same U hu',same S hs,h S hs U hk hu]

/-- The full set of non-movable coordinates is small, even if the
exception set in Stable.flexible contains additional coordinates. -/
theorem few_immovable {Y : Type} (R : Finset Y) (hc : R.card ≤ k)
    (J : Y → Finset (Fin M)) :
    (univ.filter fun j => ¬ Stable.Move R J (Stable.width M k) j).card ≤ k := by
  obtain ⟨B,hB,h⟩ := Stable.flexible R hc J
  refine (card_le_card ?_).trans hB
  intro j hj
  by_contra he
  exact (mem_filter.mp hj).2 (h j he)

/-- On the constructed rows and all their subsets alone, even zero
retained examples suffice. This constant-in-the-sample learner has
no order-invariance requirement. -/
theorem rows_alone (hM : k < M) (L : ℤ) :
    ∃ g : Stable.Rule (Stable.Loc M), ∀ S ⊆ Stable.data L (Stable.allRows M k L),
      Stable.Works 0 g S := by
  refine ⟨fun _ x => ∃ i, 2*L < x i, ?_⟩
  intro S hS
  refine ⟨?_,∅,empty_subset _,le_rfl,fun _ _ _ => rfl⟩
  intro a ha
  obtain ⟨r,hr,rfl⟩ := mem_image.mp (hS ha)
  have had : Stable.Admissible L k r.1 := by
    unfold Stable.allRows at hr
    exact (mem_filter.mp (mem_product.mp hr).1).2
  have hf := had.few
  have small : (Stable.inactive r.1).card < (univ : Finset (Fin M)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt hf hM
  obtain ⟨i,_,hi⟩ := exists_mem_not_mem_of_card_lt_card small
  have hne : r.1 i ≠ 0 := fun e => hi (Stable.mem_inactive.mpr e)
  have hn := had.nn i
  have hu := had.bound i
  change (∃ j, 2 * L < Stable.entry L r.2 (r.1 j)) ↔ r.2 = true
  constructor
  · rintro ⟨j,hj⟩
    have hjb := had.bound j
    by_contra e
    unfold Stable.entry at hj
    simp only [e,if_false] at hj
    split at hj <;> omega
  · intro hb
    refine ⟨i,?_⟩
    simp only [Stable.entry,hne,hb,if_false,if_true]
    omega

/-- Each middle entry is at most twice the preceding middle entry. -/
theorem middle_step (d : ℕ) : Stable.middle (d+1) ≤ 2 * Stable.middle d := by
  cases d with
  | zero => decide
  | succ n =>
    let r := (n+2)/2-1
    have he : (n+1+1)/2 = r+1 := by unfold r; omega
    unfold Stable.middle
    rw [he, Nat.choose_succ_succ', two_mul]
    exact Nat.add_le_add (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)

theorem middle_next (d : ℕ) : Stable.middle (d+1) ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    exact (middle_step (d+1)).trans (by
      rw [pow_succ, Nat.mul_comm (2^d)]
      exact Nat.mul_le_mul_left _ ih)

/-- Checks the finite inputs to the arbitrary-width discussion. -/
theorem between (hd : 1 ≤ d) (lo : Stable.middle d ≤ M)
    (hi : M < Stable.middle (d+1)) (hn : d ≤ N) :
    Paper.VC M N d ∧ Paper.Pure M N (80*(d+1)) ∧ ∀ k, Paper.Pure M N k → d ≤ k := by
  have hv : Paper.VC M N d := by
    refine ⟨(Paper.shattering hn).mpr lo, ?_⟩
    intro s hs
    by_contra! h
    have hu : Stable.middle s ≤ M := Stable.feature_bound hs
    have hle : Stable.middle (d+1) ≤ Stable.middle s := by
      rcases (show d+1 ≤ s by omega).eq_or_lt with e|e
      · exact le_of_eq (congrArg Stable.middle e)
      · exact (Stable.middle_lt (by omega) e).le
    exact Nat.not_le_of_lt hi (hle.trans hu)
  exact ⟨hv,Paper.unlabeled hv ((Stable.middle_pos d).trans_le lo)
    (hi.le.trans (middle_next d))⟩

private theorem even_upper (n : ℕ) :
    (2*n+1)*n.centralBinom^2 ≤ 4^(2*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left (c := (n+1)^2) _ (by positivity)
    calc
      (n+1)^2*((2*(n+1)+1)*(n+1).centralBinom^2) =
          (2*n+3)*((n+1)*(n+1).centralBinom)^2 := by ring
      _ = (2*n+3)*(2*(2*n+1)*n.centralBinom)^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
      _ ≤ (n+1)^2*16*((2*n+1)*n.centralBinom^2) := by
        have h : 0 ≤ (2*n+1)*n.centralBinom^2 := Nat.zero_le _
        nlinarith only [h]
      _ ≤ (n+1)^2*16*4^(2*n) := Nat.mul_le_mul_left _ ih
      _ = (n+1)^2*4^(2*(n+1)) := by rw [Nat.mul_add,pow_add]; ring

/-- Complements Stable.middle_est for the last row of the summary table. -/
theorem middle_size (hd : 1 ≤ d) :
    4^d ≤ 16*d*(Stable.middle d)^2 ∧ d*(Stable.middle d)^2 ≤ 4^d := by
  refine ⟨Stable.middle_est hd,?_⟩
  let n := d/2
  have he : Stable.middle (2*n) = n.centralBinom := by
    unfold Stable.middle
    rw [show 2*n/2 = n by omega]
    rfl
  have hu := even_upper n
  rcases (show d = 2*n ∨ d = 2*n+1 by unfold n; omega) with h|h
  · rw [h,he]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ (2*n))).trans hu
  · rw [h]
    have hm := middle_step (2*n)
    rw [he] at hm
    calc
      (2*n+1)*(Stable.middle (2*n+1))^2 ≤ (2*n+1)*(2*n.centralBinom)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
      _ = ((2*n+1)*n.centralBinom^2)*4 := by ring
      _ ≤ 4^(2*n)*4 := Nat.mul_le_mul_right _ hu
      _ = 4^(2*n+1) := by rw [pow_succ]

/-- The parameter u alone cannot be the displayed input of both examples. -/
theorem raw_pair_conflict (u : Stable.Loc M) :
    ¬ Stable.Sep ({(u,false),(u,true)} : Stable.Sample (Stable.Loc M)) := by
  rintro ⟨j,h⟩
  exact (lt_irrefl (u j)) (h (u,false) (by simp) (u,true) (by simp) rfl rfl)

/-- Recover the parameter from the actual labeled observation. -/
def recover (L : ℤ) (a : Stable.Loc M × Bool) : Stable.Loc M :=
  fun j => if a.1 j = -1 then 0 else if a.2 then 4*L-a.1 j else a.1 j

theorem recover_lab {L : ℤ} (r : Stable.Row M) (hu : Stable.Admissible L k r.1) :
    recover L (Stable.lab L r) = r.1 := by
  funext j
  have := hu.nn j
  have := hu.bound j
  simp only [recover, Stable.lab,Stable.loc,Stable.entry]
  split_ifs <;> omega

/-- Exactly the tests for membership in each S_i on the union. -/
theorem membership {L : ℤ} {a : Stable.Loc M × Bool}
    (h : ∃ i, a ∈ Stable.data L (Stable.rows k L i)) (j : Fin M) :
    a ∈ Stable.data L (Stable.rows k L j) ↔ 0 < recover L a j := by
  constructor
  · intro ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,hne⟩ := Stable.mem_rows.mp hr
    rw [recover_lab r hu]
    exact lt_of_le_of_ne (hu.nn j) (Ne.symm hne)
  · obtain ⟨i,hi⟩ := h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    have hu := (Stable.mem_rows.mp hr).1
    rw [recover_lab r hu]
    intro hp
    exact mem_image_of_mem _ (Stable.mem_rows.mpr ⟨hu,hp.ne'⟩)
/-- The pair associated with u agrees exactly on its inactive coordinates. -/
theorem tied_iff {L : ℤ} {u : Stable.Loc M} (hu : Stable.Admissible L k u)
    (i : Fin M) :
    Stable.loc L (u,false) i = Stable.loc L (u,true) i ↔ u i = 0 := by
  have := hu.nn i
  have := hu.bound i
  simp only [Stable.loc,Stable.entry,Bool.false_eq_true,if_false,if_true]
  split_ifs <;> omega

/-- The displayed separation bound also covers points from different parameters. -/
theorem separate_at {L : ℤ} (i : Fin M) {x y : Stable.Loc M}
    (hx : (x,false) ∈ Stable.data L (Stable.rows k L i))
    (hy : (y,true) ∈ Stable.data L (Stable.rows k L i)) :
    1 ≤ x i ∧ x i ≤ L ∧ L < 3*L ∧ 3*L ≤ y i ∧ y i < 4*L := by
  obtain ⟨u,hu,hi,rfl⟩ := (Stable.mem_encoded_sample i x false).mp hx
  obtain ⟨v,hv,hj,rfl⟩ := (Stable.mem_encoded_sample i y true).mp hy
  have := hu.bound i
  have := hv.bound i
  simp only [Stable.loc,Stable.entry,hi.ne',hj.ne',Bool.false_eq_true,if_false,if_true]
  omega

/-- The overlap lemma directly in terms of labeled samples. All intermediate
sets U consist of actual observations. No condition is imposed on u i in the
last conclusion. -/
theorem encoded_overlap (hM : 2*k*k+k < M) (L : ℤ)
    {g : Stable.Rule (Stable.Loc M)}
    (hg : ∀ i, Stable.Works k g (Stable.data L (Stable.rows k L i))) :
    ∃ i : Fin M, ∃ K : Stable.Sample (Stable.Loc M),
      K ⊆ Stable.data L (Stable.rows k L i) ∧ K.card ≤ k ∧
      (∀ U, K ⊆ U → U ⊆ Stable.data L (Stable.rows k L i) → g U = g K) ∧
      ∀ u : Stable.Loc M, Stable.Admissible L k u →
        ∀ b : Bool, g K (Stable.loc L (u,b)) ↔ b = true := by
  obtain ⟨i,R,hR,hr,hs,hf⟩ := Stable.overlap hM L hg
  refine ⟨i,Stable.data L R,image_mono _ hR,card_image_le.trans hr,?_,
    fun u hu b => hf (u,b) hu⟩
  intro U hKU hUS
  let A := (Stable.rows k L i).filter (fun r => Stable.lab L r ∈ U)
  have hRA : R ⊆ A := fun r hr' =>
    mem_filter.mpr ⟨hR hr',hKU (mem_image_of_mem _ hr')⟩
  have he : Stable.data L A = U := by
    ext p
    constructor
    · intro h
      obtain ⟨r,hr',rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hr').2
    · intro hp
      obtain ⟨r,hr',rfl⟩ := mem_image.mp (hUS hp)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hr',hp⟩)
  exact (congrArg g he).symm.trans (hs A hRA (filter_subset _ _))

/-- The pointwise level formula in the one-step proof agrees with the total
integer map on every encoding used there. A level at zero is fixed. -/
theorem slide_encoding {L c w s : ℤ} (b : Bool) (hc : 1 ≤ c)
    (h0 : 0 ≤ s) (hs : s ≤ L) (hp : c ≤ s → 0 < s+w) :
    Stable.slide L c w (Stable.entry L b s) =
      Stable.entry L b (if s < c then s else s+w) := by
  cases b <;> simp only [Stable.entry,Stable.slide,Bool.false_eq_true,if_true,if_false]
  all_goals split_ifs <;> omega

/-- The image of a set of admissible indices has the same cardinality. -/
theorem data_card {L : ℤ} {i : Fin M} {R : Finset (Stable.Row M)}
    (h : R ⊆ Stable.rows k L i) : (Stable.data L R).card = R.card := by
  apply card_image_iff.mpr
  intro a ha b hb e
  have ee := congrArg (recover L) e
  rw [recover_lab a (Stable.mem_rows.mp (h ha)).1,
      recover_lab b (Stable.mem_rows.mp (h hb)).1] at ee
  have eb := congrArg Prod.snd e
  exact Prod.ext ee eb

end Alignment
