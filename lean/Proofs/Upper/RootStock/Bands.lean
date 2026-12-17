import Statements.RootStock
import Proofs.Upper.PathRank.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}
    {l u' : O → ℝ} {c : ℝ}

open Shorten

theorem bands [Fintype K] [Fintype O] {c : K → Finset O} {T : K → O → ℤ}
    {f g : K → ℝ} (hs : Tree.Shape p c p ∅ univ) (he : Fits L T)
    (ho : ∀ a, ∀ i ∉ c a, T a i = 0) (hd : 0 ≤ δ)
    (hf : ∀ a, f a ≤ δ) (hg : ∀ a, -g a ≤ δ)
    (hy : ∀ a, f a ≤ evaluate (T a) y ∧ evaluate (T a) y ≤ g a) :
    ∃ w, (∀ a, f a ≤ evaluate (T a) w ∧ evaluate (T a) w ≤ g a) ∧
      ∀ i, |w i| ≤ Tree.treeCost p p L * δ := by
  let e : K ⊕ K → K := Sum.elim id id
  let R := Sum.elim T (fun a => -T a)
  let b := Sum.elim f (fun a => -g a)
  have shape := hs.pull e univ (fun _ _ => mem_univ _) (g:=c ∘ e) (fun _ _ => Subset.rfl)
  have hR : Fits L R := by
    rintro (a|a) i
    · exact he a i
    · simpa [R] using he a i
  have h₀ : ∀ a, ∀ i ∉ (c ∘ e) a, R a i = 0 := by
    rintro (a|a) i hi
    · exact ho a i hi
    · simp [R,ho a i (show i ∉ c a from hi)]
  have hb : ∀ a, b a ≤ δ := by rintro (a|a); exact hf a; exact hg a
  have h₁ : ∀ a, b a ≤ evaluate (R a) y := by
    rintro (a|a)
    · exact (hy a).1
    · simpa only [R,b,Sum.elim_inr,Rays.evaluate_neg,neg_le_neg_iff] using (hy a).2
  obtain ⟨w,hw,hb'⟩ := Tree.tree_extension p p L _ R b δ shape hR h₀ hd hb ⟨y,h₁⟩
  refine ⟨w,fun a => ⟨hw (.inl a),?_⟩,hb'⟩
  simpa only [R,b,Sum.elim_inr,Rays.evaluate_neg,neg_le_neg_iff] using hw (.inr a)

open Track

abbrev Band (s : Span) (K I : Type) (P : Finset O) := (Slots s K × I) ⊕ ↥P

noncomputable def Track.tests [Fintype I] [DecidableEq O] (X : Track d I J K O)
    (G : Layout O) (s : Span) (P : Finset O) (t : ℕ) : Band s K I P → Layout.Key s O → ℤ :=
  Sum.elim (generators (X.frames s) (X.columns G s))
    (fun i j => if j = G.key s t i.val then 1 else 0)

def bandValue (s : Span) (K I : Type) (P : Finset O) (l : O → ℝ) :
    Band s K I P → ℝ := Sum.elim (fun _ => 0) (fun i => l i.val)

def bandDate (s : Span) (K I : Type) (P : Finset O) (t : ℕ) :
    Band s K I P → ℕ := Sum.elim (fun a => a.1.1.val) (fun _ => t)

end VASS.Ordinary.Travel.Pricing
