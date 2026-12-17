import Statements.ReadingSections
import Proofs.Upper.PaidSections.Pool
import Proofs.Upper.SidePayment.Planar

/-! If one of the matching letters admits the net movement, the two paid lists can be combined at the receiving occurrence. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

theorem settle_at (hb : PaidBlock G C T S J a b x cs us es vs fs m t' g)
    (hf : Greedy.Full Visit.letter Ω es)
    (ha : ∃ I ∈ Ω, Letter.admits I g.sum) :
    SettledBlock T x cs us es vs fs := by
  obtain ⟨I,hi,ha⟩ := ha
  obtain ⟨V,hv,rfl⟩ := hf I hi
  have h₀ : Assigned Visit.letter Letter.generates [V] [g.sum] :=
    List.Forall₂.cons ha List.Forall₂.nil
  have hu : Uses Visit.letter Ω [V] := by
    intro W hw
    rw [List.mem_singleton.mp hw]
    exact hi
  have hfull : Greedy.Full Visit.letter Ω (us++es) := by
    intro i hl
    obtain ⟨U,hm,he⟩ := hf _ hl
    exact ⟨U,List.mem_append_right _ hm,he⟩
  obtain ⟨u,hu,he⟩ := Assigned.relocate h₀ hu hfull
  obtain ⟨v,ht,hv'⟩ := hb.first.add hu
  obtain ⟨hp,hp'⟩ := hb.adjust u v he ht
  refine ⟨_,hv'.append hb.last,?_,?_⟩
  · rwa [← List.append_assoc]
  rwa [← List.append_assoc (moves fs)]

theorem settle_on_word (hb : PaidBlock G C T S J a b x cs us es vs fs m t' g)
    (h : SettledBlock T x cs us es vs fs) :
    Settles G C T S x a b cs (us++es++vs) := by
  obtain ⟨z,hz,hp,he⟩ := h
  refine ⟨fs,z,hb.visits,(List.Forall₂.length_eq hb.aligned).symm,hb.retained,hb.free,hz,hp,?_⟩
  simpa only [List.append_assoc] using he

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
