import Proofs.Upper.DeferredVisits.Immediate

/-! Restriction, concatenation, and a binary test. Later heights
are selected strictly inside the window left by earlier calls. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}
    {I : Entrances G A L} {V : SelectionRule G A T}
    {Q : Stock d → List (Visit d L) → Prop} {m : List (Stock d)}

namespace SelectionRule

theorem under_iff {P : Prop} : V.Under cs P ↔ (V.Accepts cs → P) := by
  unfold Under
  split
  · rename_i h
    have h₀ : V.Accepts cs := ⟨fun he => (he h).elim,fun _ _ _ _ => by rw [h];trivial⟩
    exact ⟨fun h _ => h,fun h => h h₀⟩
  rfl

theorem Under.map {P P' : Prop} (h : V.Under cs P) (f : P → P') :
    V.Under cs P' :=
  under_iff.mpr fun hc => f (under_iff.mp h hc)

theorem Accepts.sub (h : V.Accepts cs) (hl : ds ⊆ cs) : V.Accepts ds :=
  ⟨fun hn _ he => h.1 hn _ (hl he),fun _ he => h.2 _ (hl he)⟩

theorem Accepts.fixed (h : V.Accepts cs)
    (he : List.Forall₂ (fun C D => C.first = D.first ∧ C.last = D.last ∧ C.letter = D.letter)
      cs ds) : V.Accepts ds := by
  have h₀ : ∀ E ∈ ds, ∃ F ∈ cs,
      F.first = E.first ∧ F.last = E.last ∧ F.letter = E.letter := by
    clear h
    induction he with
    | nil => simp
    | cons h _ ih =>
      intro E hE
      rcases List.mem_cons.mp hE with rfl|hh
      · exact ⟨_,List.mem_cons_self,h⟩
      obtain ⟨F,hF,h₁⟩ := ih E hh
      exact ⟨F,List.mem_cons_of_mem _ hF,h₁⟩
  constructor
  · intro hn E hE
    obtain ⟨F,hF,h₁,h₂,h₃⟩ := h₀ E hE
    unfold PoolAt
    rw [←h₁,←h₂,←h₃]
    exact h.1 hn F hF
  intro E hE
  obtain ⟨F,hF,_,_,h₃⟩ := h₀ E hE
  rw [←h₃]
  exact h.2 F hF

theorem Accepts.source (h : V.Accepts cs) (hv : Visits G A a b cs) :
    ∀ v ∈ moves cs, V.allowed.getD (fun _ => True) v := by
  intro v hg
  obtain ⟨E,hE,he⟩ := List.mem_flatMap.mp hg
  have h' := (hv.mem hE).2.2
  obtain ⟨k,h₁,h₂,h₃⟩ := h'.source.mem he
  exact h.2 E hE v (h'.include_moves k h₁ h₂ v h₃)

theorem Accepts.assigned (h : V.Accepts cs)
    (ha : Assigned Visit.letter Letter.generates cs m) :
    ∀ v ∈ m, V.allowed.getD (fun _ => True) v := by
  induction ha with
  | nil => simp
  | cons hc _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact h.2 _ List.mem_cons_self _ hc
    exact ih (h.sub (fun _ he => List.mem_cons_of_mem _ he)) v hv

end SelectionRule

theorem Query.request (h : Query V x a b cs μ R p q k) :
    Scales.Request d p q k (fun i j => V.Under cs
      (V.answer x a b cs.length (μ (R i)) (R j) (moves cs))) := h

theorem Query.raise (h : Query V x a b cs μ R p q k) (hk : k ≤ n) :
    Query V x a b cs μ R p q n :=
  h.request.map hk fun _ _ he => he

theorem Query.inside (h : Query V x a b cs μ R p q k) (hi : p ≤ i) (hj : j ≤ q) :
    Query V x a b cs μ R i j k :=
  fun _ _ _ ha hb hw => h _ _ _ (hi.trans ha) (hb.trans hj) hw

theorem Query.nil (hp : ∀ i ∈ T, 0 ≤ x i) :
    Query V x a a ([] : List (Visit d L)) μ R p q k := by
  intro i j z _ _ hw
  exact ⟨i,j,⟨le_rfl,le_rfl,(Nat.add_le_add_left
    (Scan.width_mono d (Nat.le_add_left ..)) _).trans hw⟩,
      SelectionRule.under_iff.mpr fun _ => V.direct (Cover.nil (L := L) hp)⟩

theorem Query.append (hm : Monotone μ) (hr : Monotone R) (ha : a ≤ b) (hb : b ≤ c)
    (hu : Query V x a b cs μ R p q k)
    (hv : Query V (x+(moves cs).sum) b c ds μ R p q l) :
    Query V x a c (cs++ds) μ R p q (k+l) := by
  have hs := hu.request.pair hv.request (fun hi hj h =>
    h.map (V.relax (hm (hr hi)) (hr hj)))
  apply hs.map le_rfl
  intro i j h
  apply SelectionRule.under_iff.mpr
  intro hs'
  rw [List.length_append,moves_append]
  exact V.append ha hb
    (SelectionRule.under_iff.mp h.1 (hs'.sub (List.subset_append_left ..)))
    (SelectionRule.under_iff.mp h.2 (hs'.sub (List.subset_append_right ..)))

theorem Query.branch {r : ℕ}
    (yes : ∀ j, p ≤ j → j ≤ q → AllRaised G A (R j) r →
      Query V x a b cs μ R p j k)
    (no : ∀ i, p ≤ i → i ≤ q → ¬AllRaised G A (R i) r →
      Query V x a b cs μ R i q l) :
    Query V x a b cs μ R p q (max k l+1) := by
  intro i j z hi hj hw
  let u := i + Scan.width d (max k l+z)
  rw [show max k l+1+z = max k l+z+1 by omega] at hw
  have huv : u + Scan.width d (max k l+z) ≤ j := StockPath.bisect d i j _ hw
  have hu : i ≤ u := Nat.le_add_right ..
  have hv : u ≤ j := (Nat.le_add_right ..).trans huv
  by_cases ht : AllRaised G A (R u) r
  · have hs := (yes u (hi.trans hu) (hv.trans hj) ht).raise (le_max_left k l)
    obtain ⟨m,n,⟨ha,hb,hc⟩,he⟩ := hs i u z hi le_rfl le_rfl
    exact ⟨m,n,⟨ha,hb.trans hv,hc⟩,he⟩
  have hs := (no u (hi.trans hu) (hv.trans hj) ht).raise (le_max_right k l)
  obtain ⟨m,n,⟨ha,hb,hc⟩,he⟩ := hs u j z le_rfl hj huv
  exact ⟨m,n,⟨hu.trans ha,hb,hc⟩,he⟩

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
