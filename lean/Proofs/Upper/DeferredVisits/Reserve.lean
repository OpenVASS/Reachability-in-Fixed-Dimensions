import Proofs.Upper.DeferredVisits.Failure

/-! A reserved suffix is paid at once. The prefix may still
have outstanding work when it is attached to the suffix. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}
    {I : Entrances G A L} {V : SelectionRule G A T}
    {Q : Stock d → List (Visit d L) → Prop} {m : List (Stock d)}

theorem Query.reserve {m : List (Stock d)}
    (hc : SelectionTest V I μ) (hr : Monotone R)
    (hu : Visits G A a C.first us) (hv : Visits G A C.first b (C::vs))
    (ht : AllRaised G A (R q) C.last)
    (hm : Ledger.Assigned Visit.letter Letter.generates (C::vs) m)
    (hds : V.Accepts us → V.Accepts ds ∧ ∀ v ∈ moves ds, V.allowed.getD (fun _ => True) v)
    (hl : ds.length = us.length) (hp : Ledger.Paid T x (moves ds++m))
    (he : Preserves (moves (us++C::vs)) (moves ds++m))
    (hs : Query V x a C.first ds μ R p q k) :
    Query V x a b (us++C::vs) μ R p q k := by
  intro i j z hi hj hw
  obtain ⟨u,v,hwin,hd⟩ := hs i j z hi hj hw
  have ht' : AllRaised G A (R v) C.last :=
    fun l h => (ht l h).lower (hr (hwin.2.1.trans hj))
  obtain ⟨t,hy,hy'⟩ := visit_pools G A (R v) b C vs hv ht' m hm
  refine ⟨u,v,hwin,?_⟩
  have h₂ : V.answer (x+(moves ds).sum) C.first b (C::vs).length (μ (R u)) (R v) m := by
    apply V.direct
    intro l r ha hb _
    refine ⟨t,(hy.sub ha (by omega)).relax (hc.cap _) le_rfl,?_,?_⟩
    · rw [← List.length_map (f:=Site.move),hy',← (List.Forall₂.length_eq hm)]
      exact Nat.le_mul_of_pos_right _ (hc.positive _)
    rw [hy']
    exact ⟨.refl _,hp.last⟩
  apply SelectionRule.under_iff.mpr
  intro h
  obtain ⟨h₁,hdv⟩ := hds (h.sub (List.subset_append_left ..))
  have h₃ := h.sub (List.subset_append_right ..)
  rw [List.length_append,← hl]
  refine V.transfer he ?_ (V.append hu.le hv.le (SelectionRule.under_iff.mp hd h₁) h₂)
  intro w hw
  rcases List.mem_append.mp hw with hw|hw
  · exact hdv w hw
  exact h₃.assigned hm w hw

theorem Query.reserved_prefix (hk : 1 ≤ K) (hK : Retention G A L T K)
    (hc : SelectionTest V I μ) (hr : Monotone R) (hv : Visits G A a b (us++C::vs))
    (hu : Uses Visit.letter Ω (us++C::vs)) (hf : Full Visit.letter Ω (C::vs))
    (hp : Ledger.Paid T x (moves (us++C::vs))) (ht : AllRaised G A (R q) C.last)
    (ih : ∀ a' ds, Visits G A a a' ds → Uses Visit.letter Ω ds →
      ds.length = us.length → Regular T K x ds → Ledger.Paid T x (moves ds) →
      Query V x a a' ds μ R p q k) :
    Query V x a b (us++C::vs) μ R p q k := by
  obtain ⟨c,h₁,h₂⟩ := hv.divide
  obtain ⟨rfl,_,_⟩ := h₂.bounds
  have huu : Uses Visit.letter Ω us :=
    fun D h => hu D (List.mem_append_left _ h)
  rw [moves_append] at hp
  obtain ⟨ds,r,t,hds,hr',hg,ha,hpay,he⟩ :=
    retain_stock G A T K hk hK a _ b us _ Ω x h₁ h₂ huu hf hp
  rw [← moves_append] at he
  exact Query.reserve hc hr h₁ h₂ ht ha
    (fun h => ⟨h.fixed hr'.fixed,(h.fixed hr'.fixed).source hds⟩) hr'.length.symm hpay he
    (ih _ ds hds (hr'.uses huu) hr'.length.symm hg hpay.first)

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
