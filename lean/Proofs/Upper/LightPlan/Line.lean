import Proofs.Upper.LightPlan.Projection

/-! After adjoining the opening a line has tested rank at most
two. Its positive cone can be tested at two extreme rows. This
argument permits both signs on the original line. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}
variable {Q : Range} {Z : Space d} {B' : ℕ}

open Alphabet

def Reduces (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (x : Stock d)
    (a b : ℕ) (m : List (Stock d)) (t : ℕ) :=
  ∃ D : Finset (Fin d), ∃ y : Stock d, D.card ≤ t ∧ Ledger.Paid D y m ∧
    ∀ M h N, Service G A D y a b M h N m → Service G A T x a b M h N m

theorem reduce_line (sc : Scene G A H L) (ho : OfferedList G A a b m)
    (hp : Ledger.Paid T x m) (hr : rankOn (silentSpace H A.waiting) T ≤ 1) :
    Reduces G A T x a b m (rankOn (silentSpace H A.waiting) T+1) := by
  by_cases h₀ : rankOn (silentSpace H A.waiting) T = 0
  · have he : changing T m = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,v,hv,hv'⟩ := changes_iff.mp hi
      have h := Submodule.finrank_eq_zero.mp h₀
      have hz : mask T v ∈ (silentSpace H A.waiting).map (mask T) :=
        ⟨v,silent_offers sc.space ho v hv,rfl⟩
      rw [h,Submodule.mem_bot] at hz
      exact hv' (mask_zero.mp hz i hi)
    refine ⟨changing T m,x,by simp [he],hp.sub (fun _ h => (changes_iff.mp h).1),?_⟩
    exact fun _ _ _ hs => hs.restore (idle_paid hp)
  obtain ⟨D,_,Z,y,hZ,_,hD,hy,hpos,hpay,heq,hfree⟩ :=
    with_opening T A.waiting (silent_offers sc.space ho) hp
  obtain ⟨S,hS,hS',_,hs⟩ :=
    planar_tests (silentSpace Z A.waiting) D (by omega) hpos
  refine ⟨S,y,by omega,hpay.sub hS,?_⟩
  intro M h N hserv
  obtain ⟨t,ht,hn,hq,hp'⟩ := service_transfer (sc.space.trans hZ) hy hs hserv
  have h : Service G A D x a b M h N m :=
    ⟨t,ht,hn,hq,hp'.mono (fun i hi => (heq i hi).le)⟩
  exact h.restore hfree

theorem ordinary_cases (sc : Scene G A H L) (ho : OfferedList G A a b m)
    (hp : Ledger.Paid T x m) (h₁ : rankOn H A.waiting + T.card ≤ k ∨
      (rankOn (silentSpace H A.waiting) T ≤ 1 ∧
        rankOn H A.waiting + rankOn (silentSpace H A.waiting) T + 1 ≤ k)) :
    ∃ D : Finset (Fin d), ∃ y : Stock d, rankOn H A.waiting + D.card ≤ k ∧
      Ledger.Paid D y m ∧ ∀ M h N, Service G A D y a b M h N m → Service G A T x a b M h N m := by
  rcases h₁ with h|⟨hr,h⟩
  · exact ⟨T,x,h,hp,fun _ _ _ hs => hs⟩
  obtain ⟨D,y,hD,hp,hs⟩ := reduce_line sc ho hp hr
  exact ⟨D,y,by omega,hp,hs⟩

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
