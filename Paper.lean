import StableCompression

/-! A second statement of the results using the notation and definitions in
the paper. Realizability is expressed by an actual cut, including for the
unlabeled and proper predicates. The proofs below check the correspondence
with the predicates in the main development. -/
open Finset
open scoped Classical
noncomputable section
namespace Paper
variable {M N d s k b : ℕ}

abbrev X (M N : ℕ) := Fin M → Fin N
abbrev Data (M N : ℕ) := Finset (X M N × Bool)
abbrev Prediction (M N : ℕ) := X M N → Prop
abbrev Rule (M N : ℕ) := Data M N → Prediction M N

def cut (j : Fin M) (t : ℕ) (x : X M N) : Prop := t ≤ (x j).val
def fits (S : Data M N) (p : Prediction M N) : Prop :=
  ∀ a ∈ S, p a.1 ↔ a.2 = true
def Realizable (S : Data M N) : Prop := ∃ j, ∃ t ≤ N, fits S (cut j t)
def H (p : Prediction M N) : Prop := ∃ j, ∃ t ≤ N, p = cut j t

theorem realizable_iff (S : Data M N) : Realizable S ↔ Stable.Sep S :=
  (Stable.sep_iff S).symm

def StableRule (k : ℕ) (g : Rule M N) : Prop :=
  ∀ S, Realizable S → fits S (g S) ∧
    ∃ K ⊆ S, K.card ≤ k ∧ ∀ U, K ⊆ U → U ⊆ S → g U = g S

def Scheme (M N k : ℕ) (A : Type) : Prop :=
  ∃ (keep : Data M N → Data M N) (message : Data M N → A)
    (decode : Data M N → A → Prediction M N),
    ∀ S, Realizable S → keep S ⊆ S ∧ (keep S).card ≤ k ∧
      fits S (decode (keep S) (message S)) ∧
      ∀ U, keep S ⊆ U → U ⊆ S →
        decode (keep U) (message U) = decode (keep S) (message S)

def ProperStable (M N k : ℕ) : Prop :=
  ∃ g : Rule M N, StableRule k g ∧ ∀ S, Realizable S → H (g S)

def domain {Y : Type} (S : Finset (Y × Bool)) : Finset Y := S.image Prod.fst

def Pure (M N k : ℕ) : Prop :=
  ∃ decode : Finset (X M N) → Prediction M N, ∀ S, Realizable S →
    ∃ Z ⊆ domain S, Z.card ≤ k ∧ fits S (decode Z)

def OneWithBits (M N b : ℕ) : Prop :=
  ∃ decode : (Fin b → Bool) → Data M N → Prediction M N,
    (∀ w K, H (decode w K)) ∧ ∀ S, Realizable S →
    ∃ w, ∃ K ⊆ S, K.card ≤ 1 ∧ fits S (decode w K)

def Shatters (M N s : ℕ) : Prop :=
  ∃ x : Fin s → X M N, ∀ A : Finset (Fin s), ∃ j, ∃ t ≤ N,
    ∀ i, cut j t (x i) ↔ i ∈ A
def VC (M N d : ℕ) : Prop :=
  Shatters M N d ∧ ∀ s, Shatters M N s → s ≤ d

abbrev Concept (M N : ℕ) := {p : Prediction M N // H p}
def Teacher (k : ℕ) (T : Concept M N → Data M N) : Prop :=
  ∀ h, (T h).card ≤ k ∧ fits (T h) h.val
def Recursive (M N k : ℕ) : Prop :=
  ∃ (r : Concept M N → ℕ) (T : Concept M N → Data M N),
    Function.Injective r ∧ Teacher k T ∧
    ∀ h g, r g ≤ r h → fits (T h) g.val → h = g
def Nonclashing (M N k : ℕ) : Prop :=
  ∃ T : Concept M N → Data M N, Teacher k T ∧
    ∀ h g, fits (T h) g.val → fits (T g) h.val → h = g

theorem scheme_iff (A : Type) : Scheme M N k A ↔ Stable.Scheme M N k A := Iff.rfl
theorem rule_iff (g : Rule M N) : StableRule k g ↔ Stable.Good k g := by
  simp only [StableRule,realizable_iff]
  exact Iff.rfl
theorem proper_iff : ProperStable M N k ↔ Stable.ProperStable M N k := by
  simp only [ProperStable,rule_iff,realizable_iff]
  exact Iff.rfl
theorem pure_iff : Pure M N k ↔ Stable.Pure M N k := by
  simp only [Pure,realizable_iff]
  exact Iff.rfl
theorem bits_iff : OneWithBits M N b ↔ Stable.OneWithBits M N b := by
  simp only [OneWithBits,realizable_iff]
  exact Iff.rfl
theorem vc_iff : VC M N d ↔ Stable.VCExact M N d := Iff.rfl
theorem recursive_iff : Recursive M N k ↔ Stable.Recursive M N k := Iff.rfl
theorem nonclashing_iff : Nonclashing M N k ↔ Stable.Nonclashing M N k := Iff.rfl

theorem supports_iff :
    (∃ g : Rule M N, StableRule k g) ↔ Scheme M N k Unit := by
  constructor
  · rintro ⟨g,hg⟩
    exact Stable.good_scheme ((rule_iff g).mp hg)
  · intro h
    obtain ⟨g,hg⟩ := Stable.scheme_good (M := M) (N := N) (k := k) (msg := Unit) h
    exact ⟨g,(rule_iff g).mpr hg⟩

/-- For every nonempty message alphabet, the same size bound is attainable
exactly when a consistent rule has supports of that size. -/
theorem messages_iff (A : Type) [Nonempty A] :
    Scheme M N k A ↔ ∃ g : Rule M N, StableRule k g := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := Stable.scheme_good ((scheme_iff A).mp h)
    exact ⟨g,(rule_iff g).mpr hg⟩
  · intro h
    obtain ⟨K,m,D,hD⟩ := supports_iff.mp h
    obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨K,fun _ => a,fun C _ => D C (),?_⟩
    intro S hS
    exact hD S hS

/-! The finite reduction, including an arbitrary finite ordered level set.
All maps below are total. Only their restrictions to the sample and the
single query occur in the order condition or affect the conclusion. -/
section FiniteReduction
open Stable Stable.FiniteOrder

def OrderInvariant {D : Type} [LinearOrder D] (A : Stable.Rule (Point M D)) : Prop :=
  ∀ (S : Sample (Point M D)) (z : Point M D) (f : Point M D → Point M D),
    Sep S →
    (∀ x ∈ diagram S z, ∀ y ∈ diagram S z, ∀ j : Fin M, x j < y j ↔ f x j < f y j) →
    (A (send f S) (f z) ↔ A S z)

/-- Lemma 4. Relabeling a finite linearly ordered set by its ranks keeps
the same support bound. Comparison invariance includes the query. -/
theorem order_reduction (D : Type) [Fintype D] [LinearOrder D]
    (hN : cutoff M (Fintype.card D) ≤ N) {g : Rule M N} (hg : StableRule k g) :
    ∃ A : Stable.Rule (Point M D), Good k A ∧ OrderInvariant A := by
  obtain ⟨A,hA,hc⟩ := reduction hN ((rule_iff g).mp hg)
  let e : D ≃o Fin (Fintype.card D) := (Fintype.orderIsoFinOfCardEq D rfl).symm
  let r : Point M D → Grid M (Fintype.card D) := fun x j => e (x j)
  have sep (S : Sample (Point M D)) (hs : Sep S) : Sep (send r S) :=
    sep_send hs r (fun _ _ _ _ _ h => e.strictMono h)
  refine ⟨pull r A, fun S hs => works_pull r (hA _ (sep S hs)), ?_⟩
  intro S z f hs hf
  have hs' : Sep (send f S) := sep_send hs f (fun _ ha _ hb j =>
    (hf _ (mem_insert_of_mem (mem_image_of_mem _ ha))
        _ (mem_insert_of_mem (mem_image_of_mem _ hb)) j).mp)
  have agree : Agree (diagram S z) r (r ∘ f) := by
    intro x hx y hy j
    simpa only [Function.comp_apply,r,OrderIso.lt_iff_lt] using hf x hx y hy j
  have hs'' : Sep (send (r ∘ f) S) := by
    simpa only [send, image_image, Function.comp_def] using sep _ hs'
  change pull f (pull r A) S z ↔ pull r A S z
  rw [nested]
  exact (hc S z r (r ∘ f) agree (sep S hs) hs'').symm

/-- A fully recursive upper bound for the sufficient grid side length.
This definition uses no minimization over Ramsey witnesses. -/
def explicitSide (M k : ℕ) : ℕ :=
  let H := (M+1)^k + 1
  let T := k*M*(3*H+1) + 1
  let L := M*T + 4*H + 10
  let q := 4*L+1
  Ramsey.bound (2^(q^M * 3^(q^M))) (M*q) (2*M*q)

/-- Check the paper's parameters, including the conversion from integer levels. -/
theorem gridCutoff_formula (M k : ℕ) :
    let H := (M+1)^k + 1
    let T := k*M*(3*H+1) + 1
    let L := M*T + 4*H + 10
    let q := 4*L+1
    gridCutoff M k = Ramsey.number (M*q) (2*M*q) (2^(q^M * 3^(q^M))) := by
  have hL : (budget M k).toNat = M*span M k + 4*width M k + 10 := by
    have he : budget M k = ((M*span M k + 4*width M k + 10 : ℕ) : ℤ) := by
      simp only [budget, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [he,Int.toNat_natCast]
  dsimp only [gridCutoff, cutoff, colors, side]
  rw [hL, show M * (2 * (4 * (M * span M k + 4 * width M k + 10) + 1)) =
    2 * M * (4 * (M * span M k + 4 * width M k + 10) + 1) by ring]
  rfl

theorem gridCutoff_le_explicitSide (M k : ℕ) : gridCutoff M k ≤ explicitSide M k := by
  rw [gridCutoff_formula]
  exact Ramsey.number_le _ _ _

end FiniteReduction

/-- The sufficient cutoff displayed in the paper, including its Ramsey parameters. -/
theorem grid_at (hM : 2*k*k+k < M) (hN : Stable.gridCutoff M k ≤ N) :
    (∀ g : Rule M N, ¬ StableRule k g) ∧ (∀ A : Type, ¬ Scheme M N k A) := by
  have h := Stable.grid_lower_at hM hN
  refine ⟨fun g hg => h g ((rule_iff g).mp hg),?_⟩
  intro A hs
  obtain ⟨g,hg⟩ := Stable.scheme_good ((scheme_iff A).mp hs)
  exact h g hg

/-- The same conclusion with the recursive bound from Appendix B. -/
theorem grid_explicit (hM : 2*k*k+k < M) (hN : explicitSide M k ≤ N) :
    (∀ g : Rule M N, ¬ StableRule k g) ∧ (∀ A : Type, ¬ Scheme M N k A) :=
  grid_at hM ((gridCutoff_le_explicitSide M k).trans hN)

theorem grid (hM : 2*k*k+k < M) :
    ∃ N₀, ∀ N ≥ N₀, (∀ g : Rule M N, ¬ StableRule k g) ∧
      (∀ A : Type, ¬ Scheme M N k A) :=
  ⟨Stable.gridCutoff M k, fun _ hN => grid_at hM hN⟩

theorem labeled (hm : 0 < M) (hb : M ≤ 2^b) (N : ℕ) :
    OneWithBits M N b := bits_iff.mpr (Stable.one_with_bits hm hb N)

theorem shattering (h : s ≤ N) :
    Shatters M N s ↔ s.choose (s/2) ≤ M := Stable.shatters_iff h

theorem teaching (hm : 0 < M) (hn : 0 < N) :
    Recursive M N 1 ∧ Nonclashing M N 1 ∧ ¬ Recursive M N 0 ∧ ¬ Nonclashing M N 0 :=
  Stable.teaching_one hm hn

theorem proper (hm : 0 < M) (hn : 2 ≤ N) :
    ProperStable M N (2*M-1) ∧ ∀ k, ProperStable M N k → M ≤ 2*k+1 :=
  ⟨proper_iff.mpr (Stable.Proper.upper M N),fun _ h => Stable.Proper.lower hm hn (proper_iff.mp h)⟩

theorem unlabeled (hv : VC M N d) (hm : 0 < M) (hM : M ≤ 2^d) :
    Pure M N (80*(d+1)) ∧ ∀ k, Pure M N k → d ≤ k :=
  ⟨pure_iff.mpr (Stable.pure_upper (vc_iff.mp hv) hm hM),
    fun _ h => Stable.pure_lower (vc_iff.mp hv).1 (pure_iff.mp h)⟩

def Bounds (M d k : ℕ) := M ≤ 2*k*k+k ∧ M ≤ 3*k^2 ∧ 4^d ≤ 144*d*k^4

/-- The combined theorem in the paper, with one simultaneous cutoff. -/
theorem separation_at (d : ℕ) (hd : 1 ≤ d) (hN : Stable.commonCutoff d ≤ N) :
    let M := d.choose (d/2)
    VC M N d ∧
      (∀ k, ∀ g : Rule M N, StableRule k g → Bounds M d k) ∧
      (∀ k, ∀ A : Type, Scheme M N k A → Bounds M d k) ∧
      Pure M N (80*(d+1)) ∧ (∀ k, Pure M N k → d ≤ k) ∧
      (∀ b, M ≤ 2^b → OneWithBits M N b) ∧
      Recursive M N 1 ∧ Nonclashing M N 1 ∧ ¬ Recursive M N 0 ∧ ¬ Nonclashing M N 0 ∧
      ProperStable M N (2*M-1) ∧ (∀ k, ProperStable M N k → M ≤ 2*k+1) := by
  obtain ⟨vc,hr,hs,pu,pl,hb,r,n,r0,n0,hu,hl⟩ := Stable.separation_at d hd hN
  exact ⟨vc,fun k g hg => hr k g ((rule_iff g).mp hg),hs,pure_iff.mpr pu,
    fun k h => pl k (pure_iff.mp h),fun b h => bits_iff.mpr (hb b h),
    r,n,r0,n0,proper_iff.mpr hu,fun k h => hl k (proper_iff.mp h)⟩

theorem separation (d : ℕ) (hd : 1 ≤ d) :
    let M := d.choose (d/2)
    ∃ N₀, ∀ N ≥ N₀, VC M N d ∧
      (∀ k, ∀ g : Rule M N, StableRule k g → Bounds M d k) ∧
      (∀ k, ∀ A : Type, Scheme M N k A → Bounds M d k) ∧
      Pure M N (80*(d+1)) ∧ (∀ k, Pure M N k → d ≤ k) ∧
      (∀ b, M ≤ 2^b → OneWithBits M N b) ∧
      Recursive M N 1 ∧ Nonclashing M N 1 ∧ ¬ Recursive M N 0 ∧ ¬ Nonclashing M N 0 ∧
      ProperStable M N (2*M-1) ∧ (∀ k, ProperStable M N k → M ≤ 2*k+1) :=
  ⟨Stable.commonCutoff d,fun _ hN => separation_at d hd hN⟩
end Paper
