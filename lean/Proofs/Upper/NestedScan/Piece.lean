import Statements.NestedScan
import Proofs.Upper.NestedReply.Theorem

/-! Only a hard chunk needs to make a new lower request.
Every other case fixes its choice immediately. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z M N : ℕ}

open Scales

def DeferredPart (G : List (Arc d)) (J : Finset (Fin d)) (C : Chunk d) (E c r M h : ℕ) :=
  NestedWindows d c r (M*M) M h (Scales.Part G J C E)

theorem part_stable : Stable (Scales.Part G J C E) :=
  fun hm hh hp => hp.relax le_rfl hm hh

theorem DeferredPart.stable : Stable (DeferredPart G J C E c r) :=
  fun hm hh hp => NestedWindows.relax hp part_stable le_rfl (Nat.mul_le_mul hm hm) hm hh

/-- A condition on the source of a request. It is checked once
per sweep, before any nested window is selected. -/
abbrev SourceCondition :=
  ∀ {d : ℕ}, List (Arc d) → Space d → Finset (Fin d) → Chunk d → ℕ → ℕ → ℕ → ℕ → Prop

def Answers (T : SourceCondition) (r b c g : ℕ) :=
  ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L s h U : ℕ),
    d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → elementary b (L+s) < h →
    T G H J C n L r (elementary b (L+s)) → HardPiece G H J C n L r s h U →
    NestedReply G J C n L r s h U c g

theorem nested_piece {T : SourceCondition} (a g : ℕ) :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L U r k : ℕ) (R : ℕ → ℕ) (p q : ℕ),
      Answers T r b a g → 3 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
      Supported J H → Responsive J H → Monotone R → elementary b (L+R p) < R q →
      T G H J C n L r (elementary b (L+R p)) →
      C.Good G (R p) (R q) U → C.waiting ⊆ J →
      n+d+1 ≤ k → elementary g n + 1 ≤ k →
      Request d p q (requestWidth d g n) (fun x y =>
        DeferredPart G J C (selectionCost c r k (L+R p+U)) c (r-1)
          (Scales.budget c r k L R x) (R y)) := by
  obtain ⟨u,hu⟩ := reads_selection
  obtain ⟨v,hv⟩ := pick
  obtain ⟨f,hf⟩ := cross_at
  let c := a+u+v+f
  refine ⟨c,?_⟩
  intro d G H J C n L U r k R p q ha hr hd hd' hl hV hg hj hw hR ht ho hc hs hn hK
  have hr' : 2 ≤ r := by omega
  have hk : 1 ≤ k := by omega
  have hG : CoversClosed G H := fun _ _ h => hg (closed_space h)
  have grow {w m i : ℕ} (hw : w ≤ c) (hm : m ≤ k) :
      selectionCost w r m i ≤ selectionCost c r k i :=
    selectionCost.mono hw le_rfl hm le_rfl
  have h₀ : Shrinks (fun x y => DeferredPart G J C (selectionCost c r k (L+R p+U))
      c (r-1) (Scales.budget c r k L R x) (R y)) :=
    fun hi hj => DeferredPart.stable (Scales.budget_mono c r k L hR hi) (hR hj)
  have direct {w i j : ℕ}
      (h : Scales.Part G J C (selectionCost w r k (L+R p+U)) (selectionCost w r k (L+i)) j)
      (hw : w ≤ c) :
      DeferredPart G J C (selectionCost c r k (L+R p+U)) c (r-1) (selectionCost c r k (L+i)) j :=
    NestedWindows.fixed part_stable (h.relax (grow hw le_rfl) (grow hw le_rfl) le_rfl)
  by_cases sel : Selectable H J G.length r k C
  · apply (hv G H J C L U R p q r k hd' hl hV hG hc hr' hk sel hR).map
      (show StockPath.contactCost d ≤ requestWidth d g n by unfold requestWidth;omega)
    intro i j h
    exact direct h (by unfold c;omega)
  by_cases hit : Crosses G H C r (R p+L) (R q)
  · have h := hf G H J C L _ _ U r k hd' hl hV hg hc hr' hk hit
    exact fixed (direct h (by unfold c;omega)) h₀
  by_cases small : ∃ K, Reads G C K ∧ (LocalProjection K C.waiting C.after r ∨
      (rankOn (cycleSpace K) C.waiting ≤ r+1 ∧ K.length+d+1 ≤ k))
  · obtain ⟨K,hread,hrank⟩ := small
    obtain ⟨t,ht'⟩ := hu G K C L _ _ U r k hd' hl hV hc hr' (by omega) hread hrank
    have h : Scales.Part G J C (selectionCost u r k (L+R p+U))
        (selectionCost u r k (L+R p)) (R q) :=
      ⟨t,licensed_stops _ _ _ _ _ _ _ hc (.inl ht'.access),ht'.count,
        fun i _ => ht'.paid i (Finset.mem_univ _),ht'.finish⟩
    exact fixed (direct h (by unfold c;omega)) h₀
  have hard : HardPiece G H J C n L r (R p) (R q) U := by
    refine ⟨hc,hs,fun h => sel (.inl (.inl h)),?_,?_,?_,hit⟩
    · exact lt_of_not_ge fun h => sel (.inl (.inr h))
    · intro K hK
      have h : ¬LocalProjection K C.waiting C.after r := fun e => small ⟨K,hK,.inl e⟩
      unfold LocalProjection at h
      push Not at h
      exact h
    intro K hK he
    by_contra! h
    exact small ⟨K,hK,.inr ⟨by omega,by omega⟩⟩
  intro i j z hi hj' hq
  have ht' := (Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right
    (show elementary g n + 1 ≤ requestWidth d g n by unfold requestWidth;omega) z)) i).trans hq
  obtain ⟨x,y,hxy,h⟩ := ha G H J C n L _ _ U hd hd' hl hV hg hj hw ht ho hard
    R i j z hR (hR hi) (hR hj') ht'
  have hac : a ≤ c := by unfold c;omega
  have hM := grow (i := L+R x) hac hK
  refine ⟨x,y,hxy,?_⟩
  apply (h.relax reply_stable hac (Nat.mul_le_mul hM hM) hM le_rfl).map
  exact fun _ _ _ _ h => h.part.relax (grow hac hK) le_rfl le_rfl

end VASS.Ordinary.Raw.Terminal.Outer
