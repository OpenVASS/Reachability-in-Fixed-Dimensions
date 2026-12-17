import Proofs.Upper.Reversible.Rule
import Proofs.Upper.Reversible.Limited

namespace VASS.Ordinary.Raw

open Chain Bounds

variable {d L B D M N : ℕ} {J : Journey d} {G : List (Arc d)}

theorem unpriced_three : UnpricedThree := by
  obtain ⟨a,ha⟩ := price_free_rule
  obtain ⟨b,hb⟩ := shallow_cost a
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := (h.elementary a).pair (h.elementary b)
  refine ⟨c,?_⟩
  intro d J L hL hd h hr hp
  have hf := h.paid
  have h' := h
  obtain ⟨hl,hv,hs,hw,_⟩ := h'
  have he := (Nat.le_add_right L a).trans (elementary_ge a L)
  rcases ha J L hd hl hv hs hw hf hp with ⟨P,hP⟩ | hh
  · exact (hP.ports (hL.trans_le he) (hd.trans he)).enlarge (hc L).1
  · exact (hb J L hd h hr hh).enlarge (hc L).2

theorem NoPrice.iff : NoPrice G ↔ ¬ ∃ p : Price d, p.Proper G := by
  constructor
  · rintro h ⟨p,hp,⟨c,hc,he⟩⟩
    have hn : CycleNonnegative G p.row := by
      intro u hu
      obtain ⟨i,hi⟩ := hu.1
      suffices hh : ∀ {i j w}, Walk G i w j →
          p.potential j ≤ cost p.row w + p.potential i by
        have := hh hi
        omega
      intro i j w hw
      induction hw with
      | nil => simp
      | cons ha _ ih =>
        have := hp _ ha
        unfold Price.fee at this
        rw [cost_cons]
        omega
    exact he.ne' (h _ hn _ hc)
  · intro h f hf c hc
    let a : Arc d → ℕ := fun e => (pairing f e.change).natAbs
    have hm : ∀ e ∈ G, (pairing f e.change).natAbs ≤ G.toFinset.sup a :=
      fun _ he => Finset.le_sup (f := a) (List.mem_toFinset.mpr he)
    obtain ⟨p,rfl,hp,_⟩ := Price.potentials G f _ hf hm
    exact (hf c hc).eq_or_lt.elim Eq.symm (fun he => False.elim (h ⟨p,hp,c,hc,he⟩))

theorem cheap_cost (t : ℕ) :
    ∃ a, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
      d ≤ L → Served L J → cycleRank J.graph ≤ 3 →
      ∀ p : Price d, p.Proper J.graph → p.total J.start J.finish ≤ elementary t L →
      HasPorts J (elementary a L) := by
  obtain ⟨c,hc⟩ := Price.literal
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨a,ha⟩ := (((h.elementary t).add (.const 1)).mul (h.elementary c)).add (.const 6)
  refine ⟨a,?_⟩
  rintro d J L hd ⟨hl,hv,_,hw,_⟩ hr p hp ht
  have he : (elementary t L + 1)*elementary c L + 6 ≤ elementary a L := ha L
  have hf := hc _ _ _ _ _ _ hd hl hv hr hp hw
  refine Flat.ports (J := J) hf hv hd ((Nat.le_add_right ..).trans (elementary_ge a L))
    ?_ (by omega)
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right ht 1)).trans (by omega)

end VASS.Ordinary.Raw
