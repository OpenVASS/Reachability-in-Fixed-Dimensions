import Proofs.Upper.PaidSections.Signs
import Proofs.Upper.PaidSections.Silent

/-! Large residuals with a common sign per position can use the existing
supply and payment sections. Their sum may have either sign. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P n K E B a b j k l : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {x y z : Stock d} {p q r t f g w m u : List (Stock d)}
    {C : Visit d P} {cs ds es fs us vs : List (Visit d P)} {α s : ℝ}
    {Ω : Finset (Letter d P)}


open Linear.Grouping

variable {H : Space d}

theorem full_of_complete (hc : Greedy.Complete Visit.letter Ω n us) (hn : 0 < n) :
    Greedy.Full Visit.letter Ω us := by
  cases hc with
  | nil => contradiction
  | cons h _ =>
    intro i hi
    obtain ⟨C,hC,he⟩ := h i hi
    exact ⟨C,List.mem_append_left _ hC,he⟩

def SettledBlock (T : Finset (Fin d)) (x : Stock d)
    (cs us es vs fs : List (Visit d P)) : Prop :=
  ∃ u, Assigned Visit.letter Letter.generates (us++es++vs) u ∧
    Ledger.Paid T x (moves fs++u) ∧ Preserves (moves (cs++us++es++vs)) (moves fs++u)

theorem PaidBlock.collect (h : PaidBlock G A T R D a b x cs us es vs fs m t r)
    (hu : Assigned Visit.letter Letter.generates (us++es) u)
    (he : Preserves r u) (hp : Ledger.Paid T (x-cushion x r.sum) u) :
    SettledBlock T x cs us es vs fs := by
  obtain ⟨z,hz,ha⟩ := h.first.add hu
  obtain ⟨hpay,hpre⟩ := h.reserve u z he hp hz
  refine ⟨_,ha.append h.last,?_,?_⟩
  · rwa [← List.append_assoc]
  rwa [← List.append_assoc (moves fs)]

theorem PaidBlock.signed (h : PaidBlock G A T R D a b x cs us es vs fs m t r)
    (hu : Greedy.Uses Visit.letter Ω (cs++us++es))
    (hd : Greedy.Full Visit.letter Ω us) (he : Greedy.Full Visit.letter Ω es)
    (hs : Ledger.OneSided T r) : SettledBlock T x cs us es vs fs := by
  obtain ⟨u,ha,hu',hp⟩ := signed_pool Visit.letter Ω Letter.generates T _ _ _ _ hu hd he h.large hs
  apply h.collect ha hu'
  apply hp
  · intro i _
    rw [Pi.sub_apply]
    exact sub_nonneg.mpr (min_le_left ..)
  intro i _
  rw [Pi.add_apply,Pi.sub_apply]
  have hl : cushion x r.sum i ≤ x i + r.sum i := min_le_right ..
  linarith only [hl]

theorem PaidBlock.on_line (h : PaidBlock G A T R D a b x cs us es vs fs m t r)
    (hu : Greedy.Uses Visit.letter Ω (cs++us++es))
    (hd : Greedy.Full Visit.letter Ω us) (he : Greedy.Full Visit.letter Ω es)
    (hc : Visits G A a k (cs++us++es)) (hg : cycleSpace G ≤ H)
    (hd' : D ⊆ R) (hr : R ⊆ T)
    (he' : rankOn (silentSpace H A.waiting) D = rankOn (silentSpace H A.waiting) R)
    (hk : rankOn (silentSpace H A.waiting) R + 1 = rankOn (silentSpace H A.waiting) T)
    (hy : y ∈ silentSpace (silentSpace H A.waiting) R)
    (hp : ∀ i ∈ T \ R, 0 < y i) : SettledBlock T x cs us es vs fs := by
  exact h.signed hu hd he (h.signs hc hg hd' hr he' hk hy hp)

end VASS.Ordinary.Raw.Terminal.Retain
