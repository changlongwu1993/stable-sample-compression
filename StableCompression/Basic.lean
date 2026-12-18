import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-! Reconstruction-stable labeled compression of coordinate thresholds.
A sample is a finite set of (location, label) pairs. We allow every total
binary prediction function. A support bounds the number of retained examples.
No bound on messages or restriction to proper predictions enters the lower bound. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace Stable

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Rule (X : Type) := Sample X → X → Prop

def Fits {X : Type} (S : Sample X) (p : X → Prop) : Prop :=
  ∀ a ∈ S, (p a.1 ↔ a.2 = true)

def Supports {X : Type} (g : Rule X) (S K : Sample X) : Prop :=
  ∀ U, K ⊆ U → U ⊆ S → g U = g S

def Works {X : Type} (k : ℕ) (g : Rule X) (S : Sample X) : Prop :=
  Fits S (g S) ∧ ∃ K ⊆ S, K.card ≤ k ∧ Supports g S K

abbrev Point (M : ℕ) (D : Type) := Fin M → D
abbrev Grid (M N : ℕ) := Point M (Fin N)

/-- Realizability by a coordinate threshold, including both constant labels. -/
def Sep {M : ℕ} {D : Type} [LinearOrder D] (S : Sample (Point M D)) : Prop :=
  ∃ j : Fin M, ∀ a ∈ S, ∀ b ∈ S, a.2 = false → b.2 = true → a.1 j < b.1 j

def Good {M : ℕ} {D : Type} [LinearOrder D] (k : ℕ) (g : Rule (Point M D)) : Prop :=
  ∀ S, Sep S → Works k g S

def send {X Y : Type} [DecidableEq Y] (f : X → Y) (S : Sample X) : Sample Y :=
  S.image (fun a => (f a.1, a.2))

lemma send_mono {X Y : Type} [DecidableEq Y] {S U : Sample X} (f : X → Y) (h : U ⊆ S) :
    send f U ⊆ send f S := image_mono _ h

lemma small_lift {X Y : Type} [DecidableEq Y] {f : X → Y} {S : Finset X} {T : Finset Y}
    (h : T ⊆ S.image f) : ∃ R ⊆ S, R.card ≤ T.card ∧ T ⊆ R.image f := by
  have hpre : ∀ b : ↥T, ∃ a ∈ S, f a = b.val := fun b => mem_image.mp (h b.property)
  choose v hv he using hpre
  refine ⟨T.attach.image v, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    exact hv b
  · exact card_image_le.trans (le_of_eq card_attach)
  · intro b hb
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨⟨b, hb⟩, mem_attach _ _, rfl⟩, he ⟨b, hb⟩⟩

def pull {X Y : Type} [DecidableEq Y] (f : X → Y) (g : Rule Y) : Rule X :=
  fun S x => g (send f S) (f x)

lemma works_pull {X Y : Type} [DecidableEq Y] {S : Sample X} (f : X → Y) {k : ℕ} {g : Rule Y}
    (h : Works k g (send f S)) : Works k (pull f g) S := by
  obtain ⟨fit, K, hk, hc, hs⟩ := h
  obtain ⟨R, hr, hl, hinc⟩ := small_lift (f := fun a : X × Bool => (f a.1, a.2)) hk
  refine ⟨fun a ha => fit _ (mem_image_of_mem _ ha), R, hr, hl.trans hc, ?_⟩
  intro U h₁ h₂
  funext z
  exact congrFun (hs (send f U) (Subset.trans hinc (send_mono f h₁)) (send_mono f h₂)) (f z)

def limitRule {X Ω : Type} (u : Ultrafilter Ω) (g : Ω → Rule X) : Rule X :=
  fun S z => ∀ᶠ w in u, g w S z

lemma works_limit {X Ω : Type} {k : ℕ} (u : Ultrafilter Ω) (g : Ω → Rule X)
    (S : Sample X) (h : ∀ᶠ w in u, Works k (g w) S) :
    Works k (limitRule u g) S := by
  constructor
  · intro a ha
    exact (eventually_congr (h.mono fun _ hw => hw.1 a ha)).trans eventually_const
  · have hev : ∀ᶠ w in u, ∃ K ∈ (↑S.powerset : Set (Sample X)),
        K.card ≤ k ∧ Supports (g w) S K := by
      filter_upwards [h] with w hw
      obtain ⟨K,hk,hs⟩ := hw.2
      exact ⟨K,mem_powerset.mpr hk,hs⟩
    obtain ⟨K,hk,hK⟩ := (Ultrafilter.eventually_exists_mem_iff S.powerset.finite_toSet).mp hev
    refine ⟨K, mem_powerset.mp hk, hK.exists.choose_spec.1, ?_⟩
    intro U h₁ h₂
    funext z
    exact propext (eventually_congr (hK.mono fun _ hw =>
      Iff.of_eq (congrFun (hw.2 U h₁ h₂) z)))

/-- Send a sample across any map preserving the strict comparisons it needs. -/
lemma sep_send {M : ℕ} {D E : Type} [LinearOrder D] [LinearOrder E] [DecidableEq E]
    {S : Sample (Point M D)} (hs : Sep S) (f : Point M D → Point M E)
    (hf : ∀ a ∈ S, ∀ b ∈ S, ∀ j, a.1 j < b.1 j → f a.1 j < f b.1 j) :
    Sep (send f S) := by
  obtain ⟨j,hj⟩ := hs
  refine ⟨j, ?_⟩
  intro a ha b hb hn hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact hf x hx y hy j (hj x hx y hy hn hp)

lemma nat_rule_of {M k : ℕ} (N : ℕ → ℕ) (hn : ∀ n, N n ≥ n+1)
    (g : ∀ n, Rule (Grid M (N n))) (hg : ∀ n, Good k (g n)) :
    ∃ g : Rule (Point M ℕ), Good k g := by
  let f (n : ℕ) (x : Point M ℕ) (j : Fin M) : Fin (N n) :=
    ⟨min (x j) n, by have := hn n; omega⟩
  let u := hyperfilter ℕ
  refine ⟨limitRule u (fun n => pull (f n) (g n)), ?_⟩
  intro S hs
  refine works_limit u (fun n => pull (f n) (g n)) S ?_
  have bounds : ∀ᶠ n in u, ∀ a ∈ S, ∀ j, a.1 j ≤ n :=
    (eventually_all_finset S).mpr fun a _ => eventually_all.mpr fun j =>
      (eventually_ge_atTop (a.1 j)).filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [bounds] with n hbound
  refine works_pull (f n) (hg n _ (sep_send hs (f n) ?_))
  intro a ha b hb j hlt
  change min (a.1 j) n < min (b.1 j) n
  rwa [min_eq_left (hbound a ha j), min_eq_left (hbound b hb j)]

/-- Compactness from arbitrarily large finite grids. -/
theorem nat_rule {M k : ℕ}
    (h : ∀ n : ℕ, ∃ N ≥ n+1, ∃ g : Rule (Grid M N), Good k g) :
    ∃ g : Rule (Point M ℕ), Good k g := by
  choose N hn g hg using h
  exact nat_rule_of N hn g hg
end Stable

