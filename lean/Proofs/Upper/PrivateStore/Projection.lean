import Proofs.Upper.PrivateStore.Trim
import Statements.PolarResponse

/-! Lift through the dropped guards and forget the product controls.
Both operations keep the comparison cut and the physical movement. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

namespace Private

structure Prefix (G : List (Arc d)) (A : Chunk d) (K : List (Arc d)) (C : Chunk d)
    (f : ℕ → ℕ) (n : ℕ) : Prop where
  edges : ∀ e ∈ K, Travel.relabel f e ∈ G
  initial : Placement.project f C.start = A.start
  word : C.word.map (Travel.relabel f) = A.word.take n
  size : C.word.length = n
  waits : C.waiting = A.waiting

theorem Prefix.cut (h : Prefix G A K C f n) (hk : k ≤ n) :
    (C.word.take k).map (Travel.relabel f) = A.word.take k := by
  rw [List.map_take,h.word,List.take_take,min_eq_left hk]

theorem Prefix.state (h : Prefix G A K C f n) (hk : k ≤ n)
    (hy : Run K C.start (C.word.take k) y) :
    Run G A.start (A.word.take k) (Placement.project f y) := by
  have hu := Placement.projectRun hy h.edges
  rwa [h.initial,h.cut hk] at hu

theorem Prefix.permit (h : Prefix G A K C f n) (hk : k ≤ n) (hy : Permitted K C M T k Y) :
    Permitted G A M T k (Y.forget f) := by
  have hh := StoredChunk.permitted hy h.edges
  have he : (C.forget f).word.take k = A.word.take k := by
    rw [← h.cut hk,List.map_take]; rfl
  have h₁ : (C.forget f).start = A.start := h.initial
  have h₂ : (C.forget f).waiting = A.waiting := h.waits
  unfold Permitted at hh
  rwa [he,h₁,h₂] at hh

theorem Prefix.lift (h : Prefix G A K C f n) (hb : b ≤ n) (ht : AtPeaks K C M T a b t) :
    AtPeaks G A M T a b (t.map (Site.forget f)) := by
  induction ht with
  | nil hl => exact .nil hl
  | cons hl hr hy _ ih => exact .cons hl hr (h.permit (hr.trans hb) hy) (ih hb)

theorem Prefix.old (h : Prefix G A K C f n) (hk : k ≤ n) (ho : OfferedAt K C k β) :
    OfferedAt G A k β := by
  obtain ⟨y,hy,ho⟩ := ho
  rw [h.waits] at ho
  exact ⟨_,h.state hk hy,StoredChunk.offers ho h.edges⟩

theorem Prefix.agree (h : Prefix G A K C f n) (hd : D ⊆ C.waiting)
    (hi : InactiveRows K C.start (C.waiting \ D))
    (hf : ∀ k ≤ n, ∀ z, OfferedAt G A k z → OfferedAt K C k z) :
    OfferStore G A K (C.keep D) := by
  constructor
  · intro k hk z
    change k ≤ C.word.length at hk
    rw [h.size] at hk
    refine ⟨fun o => (hf k hk z o).keep hd,?_⟩
    rintro ⟨y,hy,ho⟩
    have ho' := (hi.next hy).offers (List.Subset.refl K) ho
    change Offers K (D ∪ (C.waiting \ D)) y.pc (marking y) z at ho'
    have he : D ∪ (C.waiting \ D) = C.waiting := by
      ext i
      simp only [Finset.mem_union,Finset.mem_sdiff]
      exact ⟨fun e => e.elim (fun hi => hd hi) And.left,
        fun hi => (em (i ∈ D)).imp_right (fun hn => ⟨hi,hn⟩)⟩
    rw [he] at ho'
    exact h.old hk ⟨y,hy,ho'⟩
  intro a b M T t hb ht
  change b ≤ C.word.length at hb
  rw [h.size] at hb
  exact ⟨_,h.lift hb (hi.peaks hd ht),by rw [Site.forget_moves,Site.guardRows_moves]⟩

end Private
end VASS.Ordinary.Raw.Terminal.Outer
