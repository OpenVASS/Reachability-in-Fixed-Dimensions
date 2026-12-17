import Statements.QuietPayment
import Proofs.Upper.RoomPayment.Silent
import Proofs.Upper.PaidVisits.Reserve
import Proofs.Upper.FreeSelection.Cost

/-! Silent entrances form a closed class for the alphabet induction. The two local estimates may use a common larger allowance. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
    {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
    {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
    {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Retain

namespace Alphabet

variable {a b : ℕ} {T : Finset (Fin d)} {μ ν : ℕ → ℕ} {cs : List (Visit d P)}

theorem relax_test (ht : VisitTest G C P μ) (hm : Monotone ν) (hc : ∀ w, μ w ≤ ν w) :
    VisitTest G C P ν := by
  refine ⟨hm,fun w => (ht.cap w).trans (hc w),fun w => (ht.positive w).trans (hc w),?_⟩
  intro B k hk hf a b t hab hb m ho
  obtain ⟨l,hl,hn,he⟩ := ht.failed B k hk hf a b t hab hb m ho
  exact ⟨l,hl.relax (hc B) le_rfl,hn.trans (hc B),he⟩

theorem Ask.widen (ha : Ask G C T α a b cs μ R p q k) (hc : ∀ w, μ w ≤ ν w) :
    Ask G C T α a b cs ν R p q k := by
  intro i j z hi hj hn
  obtain ⟨u,v,h,he⟩ := ha i j z hi hj hn
  exact ⟨u,v,h,he.weaken (hc _) le_rfl⟩

theorem sum_mem_space (hs : ∀ z ∈ m, z ∈ H) : m.sum ∈ H := by
  induction m with
  | nil => simp
  | cons z m ih =>
    rw [List.sum_cons]
    exact H.add_mem (hs z List.mem_cons_self) (ih fun i hi => hs i (List.mem_cons_of_mem _ hi))

def silent_entrances (H : Space d) (C : Chunk d) (P : ℕ) (hg : cycleSpace G ≤ H) :
    Entrances G C P where
  allows x := x ∈ silentSpace H C.waiting
  step _ hx _ h := Submodule.add_mem _ hx (sum_mem_space (silent_offers hg h.source))

end Alphabet

end VASS.Ordinary.Raw.Terminal.Outer
